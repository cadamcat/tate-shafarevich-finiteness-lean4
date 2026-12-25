-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Window

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

variable {P Q : Window p} {u v : Chips p} {f g : GatesH p}

theorem swap
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × ChipScalar (delta% (delta% (delta% ρ.1).1).2)) × ChipScalar
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ Gate (Stage.stock
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Scalar (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2) ∧ Scalar (Stage.stock
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2) ∧ Stock.pre (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% ρ.1).2) = Stock.post (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates
      (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ChipScalar (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar
      (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) (fun ρ => ChipScalar
      (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) g) u) v))) :
    (a.play f).comp (a.chip u) = (a.chip v).comp (a.play g) := by
  rw [← a.pre (g:=Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (Stage.stock (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Stock.pre (Stage.stock
    (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2))
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) f) u) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                       let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                         (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q18 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                         (q13 : Rep q11.stage u q12) => have q14 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                         ChipScalar ρ.2) q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f) u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _
                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q11)) (@Rep.reidx _ q8 _ f q5 q6 q11)) q13 :); have q15 := (Transfer.Prog.models_push _
                         (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         Gates ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre
                         (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7)
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f) u) q8 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q14 q16 :); (Transfer.doneBase q11.stage _ q17 :) :);
                         (Transfer.discharge _ _ _ _ _ q10 q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _
                         (fun ρ => Gates ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                       exact Transfer.doneClose _ _ q24))) (by
    (suffices q0 : ∀ {x12 : Stage}, ∀ {x13 : Gates x12}, ∀ {x14 : Gates x12}, ∀ {x15 : ChipScalar x12}, ∀ {x16 : ChipScalar x12}, (Gate (Stage.stock x12) x13 ∧ Gate (Stage.stock x12) x14 ∧ Scalar (Stage.stock x12) x15 ∧ Scalar
       (Stage.stock x12) x16 ∧ Stock.pre (Stage.stock x12) x13 x15 = Stock.post (Stage.stock x12) x16 x14) → @And (Gate (Stage.stock x12) x13) (@And (Scalar (Stage.stock x12) x15) (@Eq (Gates x12) (Stock.pre (Stage.stock x12) x13 x15)
       (Stock.pre (Stage.stock x12) x13 x15))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q17 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q26 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q24 g
        let q51 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q24 u
        have q57 := fun (q35 : ShelfModel.Stage) => have q55 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q38 :); have q54 := (fun (q40 : Reidx q35) (q41 : (i : ShelfModel.Sample) → Gates (q36 (q40.run i)))
          (q42 : Rep q40.stage f q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q37 q40) :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q43 :); have q53 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → ChipScalar (q36 (q40.run (q45.run i)))) (q47 : Rep q45.stage u q46) =>
          have q48 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q24 u (fun i => ⟨⟨PUnit.unit, q36 (q40.run (q45.run i))⟩, q41 (q45.run i)⟩) q46
          (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q37 q40) q45)) (@Rep.reidx _ q8 _ f q41 q42 q45)) q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q40.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q37 q40) q45) :);
          have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q49 :); have q52 := (@Transfer.Prog.fits q45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q51 q8 (fun i => ⟨⟨⟨PUnit.unit, q36 (q40.run (q45.run i))⟩, q41 (q45.run i)⟩, q46 i⟩) q48 q50 :); (Transfer.doneBase q45.stage _ q52 :) :);
          (Transfer.discharge _ _ _ _ _ q44 q53 :) :); (Transfer.discharge _ _ _ _ _ q39 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q55 :)
        have q59 := Transfer.doneClose _ _ q57
        have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q70 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q9 :); have q69 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q66 := (fun (q14 : Reidx q11.stage)
          (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage u q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run
          (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q18 :); have q65 := (fun (q20 : Reidx q14.stage)
          (q21 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run (q20.run i)))))) (q22 : Rep q20.stage v q21) => have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩) (fun i => q5 (q11.run (q14.run (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q20) :); have q25 := (@Transfer.Prog.models_push q20.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q24 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩) (fun i => q12 (q14.run (q20.run i))) q23
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q20) :); have q27 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q17 q26 u (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run (q20.run i))⟩) (fun i => q15 (q20.run i)) q25 (@Rep.reidx _ q17 _ u q15 q16 q20) :);
          have q28 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => ChipScalar ρ.1.1.1.2) q17 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q17 q26 u) v (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run
          (q20.run i))⟩, q15 (q20.run i)⟩) q21 q27 q22 :); have q29 := (@Transfer.Prog.tr_readProp q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) × ChipScalar ρ.1.1.1.2) (fun ρ =>
          Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.2 = Stock.post
          (Stage.stock ρ.1.1.1.1.2) ρ.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => ChipScalar ρ.1.1.1.2) q17 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q17 q26 u) v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run
          (q20.run i))⟩, q15 (q20.run i)⟩, q21 i⟩) q28 :); have q64 := (fun (q30 : Reidx q20.stage) (q31 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run
          (q30.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q12 (q14.run (q20.run (q30.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q15 (q20.run
          (q30.run i))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q21 (q30.run i)) ∧ Stock.pre (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run
          (q30.run i))))) (q15 (q20.run (q30.run i))) = Stock.post (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q21 (q30.run i)) (q12 (q14.run (q20.run (q30.run i))))) => have q32 := (Rep.reidx
          (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q20) q30 :); have q33 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2
          (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩) (fun i => q5 (q11.run (q14.run (q20.run (q30.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20) q30)) q32 :); have q34 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q24 u
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q30.run i))))⟩) (fun i => q15 (q20.run (q30.run i))) q33 (@Rep.reidx _ q17 _ u _
          (@Rep.reidx _ q17 _ u q15 q16 q20) q30) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q34 :); have q60 := (@Transfer.Prog.models_push q30.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q51 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q51 q8 q59) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q30.run i))))⟩, q15 (q20.run
          (q30.run i))⟩) (fun i => Stock.pre (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run (q30.run i))))) (q15 (q20.run (q30.run i)))) q34 q58 :);
          have q61 := (@Transfer.Prog.tr_readProp q30.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar
          (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q51 (Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q51 q8 q59)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run
          (q14.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q30.run i))))⟩, q15 (q20.run (q30.run i))⟩, Stock.pre (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run
          (q30.run i))))) (q15 (q20.run (q30.run i)))⟩) q60 :); have q63 := (Transfer.finish _ _ q61 (fun (q62 : ShelfModel.Sample) => q0 (q31 q62)) :); (Transfer.doneBase q30.stage _ q63 :) :);
          (Transfer.dischargeProof _ _ _ h _ q29 q64 :) :); (Transfer.discharge _ _ _ _ _ q19 q65 :) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q67 :); (Transfer.discharge _ _ _ _ _ q68 q66 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q69 :) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q71 :); (Transfer.discharge _ _ _ _ _ q72 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q73 :)
        exact Transfer.doneClose _ _ q75); clear p a u v f g swap h; intro p f g u v h); exact ⟨h.1,h.2.2.1,rfl⟩)]
  exact a.post (by (suffices q0 : ∀ {x12 : Stage}, ∀ {x13 : Gates x12}, ∀ {x14 : Gates x12}, ∀ {x15 : ChipScalar x12}, ∀ {x16 : ChipScalar x12}, (Gate (Stage.stock x12) x13 ∧ Gate (Stage.stock x12) x14 ∧ Scalar
                      (Stage.stock x12) x15 ∧ Scalar (Stage.stock x12) x16 ∧ Stock.pre (Stage.stock x12) x13 x15 = Stock.post (Stage.stock x12) x16 x14) → @And (Gate (Stage.stock x12) x14) (@And (Scalar (Stage.stock x12) x16) (@Eq
                      (Gates x12) (Stock.pre (Stage.stock x12) x13 x15) (Stock.post (Stage.stock x12) x16 x14))) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                       let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                       let q17 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                       let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
                       let q26 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q24 g
                       let q33 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
                       let q51 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q24 u
                       have q57 := fun (q35 : ShelfModel.Stage) => have q55 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
                         (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q38 :); have q54 := (fun (q40 : Reidx q35) (q41 : (i : ShelfModel.Sample) → Gates (q36 (q40.run i)))
                         (q42 : Rep q40.stage f q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q37 q40) :);
                         have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q43 :); have q53 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → ChipScalar (q36 (q40.run (q45.run i))))
                         (q47 : Rep q45.stage u q46) => have q48 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q24 u (fun i => ⟨⟨PUnit.unit, q36 (q40.run
                         (q45.run i))⟩, q41 (q45.run i)⟩) q46 (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
                         (Rep.reidx q37 q40) q45)) (@Rep.reidx _ q8 _ f q41 q42 q45)) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q40.run (q45.run i)))
                         (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q37 q40) q45) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q49 :); have q52 := (@Transfer.Prog.fits q45.stage
                         ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q51 q8 (fun i => ⟨⟨⟨PUnit.unit, q36 (q40.run
                         (q45.run i))⟩, q41 (q45.run i)⟩, q46 i⟩) q48 q50 :); (Transfer.doneBase q45.stage _ q52 :) :); (Transfer.discharge _ _ _ _ _ q44 q53 :) :); (Transfer.discharge _ _ _ _ _ q39 q54 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q55 :)
                       have q62 := Transfer.doneClose _ _ q57
                       have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q73 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                         (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q9 :); have q72 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) =>
                         have q69 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage u q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                         (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         ChipScalar ρ.2) _ _ q18 :); have q68 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q14.run (q20.run i)))))) (q22 : Rep q20.stage v q21) =>
                         have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩) (fun i => q5 (q11.run (q14.run
                         (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20)) (@Rep.reidx _ q8 _ f _
                         (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q20) :); have q25 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 q24 g (fun i =>
                         ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩) (fun i => q12 (q14.run (q20.run i))) q23 (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q20) :);
                         have q27 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q17 q26 u (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run
                         (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run (q20.run i))⟩) (fun i => q15 (q20.run i)) q25 (@Rep.reidx _ q17 _ u q15 q16 q20) :); have q28 := (@Transfer.Prog.models_push q20.stage
                         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => ChipScalar ρ.1.1.1.2) q17 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2)
                         (fun ρ => ChipScalar ρ.1.1.2) q17 q26 u) v (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run (q20.run i))⟩, q15 (q20.run i)⟩) q21 q27 q22 :);
                         have q29 := (@Transfer.Prog.tr_readProp q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) × ChipScalar ρ.1.1.1.2) (fun ρ => Gate
                         (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Stock.pre
                         (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ =>
                         ChipScalar ρ.1.1.1.2) q17 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q17 q26 u) v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run
                         (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run (q20.run i))⟩, q15 (q20.run i)⟩, q21 i⟩) q28 :); have q67 := (fun (q30 : Reidx q20.stage) (q31 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2
                         (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run (q30.run i))))) ∧ Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q12 (q14.run (q20.run
                         (q30.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q15 (q20.run (q30.run i))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q21
                         (q30.run i)) ∧ Stock.pre (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run (q30.run i))))) (q15 (q20.run (q30.run i))) = Stock.post (Stage.stock (q2 (q4.run
                         (q11.run (q14.run (q20.run (q30.run i))))))) (q21 (q30.run i)) (q12 (q14.run (q20.run (q30.run i))))) => have q32 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
                         (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩) (fun i => q12 (q14.run (q20.run (q30.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
                         (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20) q30)) (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q20) q30) :);
                         have q34 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q33 v (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩, q12
                         (q14.run (q20.run (q30.run i)))⟩) (fun i => q21 (q30.run i)) q32 (@Rep.reidx _ q17 _ v q21 q22 q30) :); have q58 := (Rep.reidx (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _
                         (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q20) q30 :); have q59 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run
                         (q30.run i)))))⟩) (fun i => q5 (q11.run (q14.run (q20.run (q30.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx
                         (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20) q30)) q58 :); have q60 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q24 u (fun i =>
                         ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q30.run i))))⟩) (fun i => q15 (q20.run (q30.run i))) q59 (@Rep.reidx _ q17 _ u _
                         (@Rep.reidx _ q17 _ u q15 q16 q20) q30) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q60 :); have q63 := (@Transfer.Prog.models_push q30.stage
                         ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q33 v)
                         (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q51 q8 q62) (fun i =>
                         ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩, q12 (q14.run (q20.run (q30.run i)))⟩, q21 (q30.run i)⟩) (fun i => Stock.pre (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run
                         (q30.run i))))))) (q5 (q11.run (q14.run (q20.run (q30.run i))))) (q15 (q20.run (q30.run i)))) q34 q61 :); have q64 := (@Transfer.Prog.tr_readProp q30.stage
                         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post
                         (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push
                         ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q17 q33 v) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table
                         (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q51 q8 q62)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q30.run i)))))⟩, q12 (q14.run (q20.run (q30.run i)))⟩, q21
                         (q30.run i)⟩, Stock.pre (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q30.run i))))))) (q5 (q11.run (q14.run (q20.run (q30.run i))))) (q15 (q20.run (q30.run i)))⟩) q63 :); have q66 := (Transfer.finish _ _ q64
                         (fun (q65 : ShelfModel.Sample) => q0 (q31 q65)) :); (Transfer.doneBase q30.stage _ q66 :) :); (Transfer.dischargeProof _ _ _ h _ q29 q67 :) :); (Transfer.discharge _ _ _ _ _ q19 q68 :) :);
                         have q70 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                         have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q70 :); (Transfer.discharge _ _ _ _ _ q71 q69 :) :); (Transfer.discharge _ _ _ _ _ q10 q72 :) :); have q74 := (Transfer.Prog.models_push _
                         (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q74 :); (Transfer.discharge _ _ _ _ _ q75 q73 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q76 :)
                       exact Transfer.doneClose _ _ q78); clear p a u v f g swap h; intro p f g u v h); exact ⟨h.2.1,h.2.2.2⟩)

theorem sandwich
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) × ChipScalar (delta% (delta% (delta% ρ.1).1).2)) × Gates
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ Scalar (Stage.stock
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Scalar (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2) ∧ (delta% ρ.2) = Stock.post
      (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2) (Stock.pre (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% ρ.1).1).2))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) × ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Gates
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
      ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => ChipScalar (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar
      (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2))
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
      (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p) f) u) v) g))) :
    a.play g = (a.chip v).comp ((a.play f).comp (a.chip u)) := by
  rw [← a.pre (g:=Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (Stage.stock (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Stock.pre (Stage.stock
    (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2))
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) f) u) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                       let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                         (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q18 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                         (q13 : Rep q11.stage u q12) => have q14 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                         ChipScalar ρ.2) q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f) u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _
                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q11)) (@Rep.reidx _ q8 _ f q5 q6 q11)) q13 :); have q15 := (Transfer.Prog.models_push _
                         (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         Gates ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre
                         (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7)
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f) u) q8 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q14 q16 :); (Transfer.doneBase q11.stage _ q17 :) :);
                         (Transfer.discharge _ _ _ _ _ q10 q18 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _
                         (fun ρ => Gates ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                       exact Transfer.doneClose _ _ q24))) (by
    (suffices q0 : ∀ {x12 : Stage}, ∀ {x13 : Gates x12}, ∀ {x14 : ChipScalar x12}, ∀ {x15 : ChipScalar x12}, ∀ {x16 : Gates x12}, (Gate (Stage.stock x12) x13 ∧ Scalar (Stage.stock x12) x14 ∧ Scalar (Stage.stock x12) x15 ∧ x16 = Stock.post
       (Stage.stock x12) x15 (Stock.pre (Stage.stock x12) x13 x14)) → @And (Gate (Stage.stock x12) x13) (@And (Scalar (Stage.stock x12) x14) (@Eq (Gates x12) (Stock.pre (Stage.stock x12) x13 x14) (Stock.pre (Stage.stock x12) x13 x14))) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
        let q26 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u
        have q56 := fun (q35 : ShelfModel.Stage) => have q54 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q38 :); have q53 := (fun (q40 : Reidx q35) (q41 : (i : ShelfModel.Sample) → Gates (q36 (q40.run i)))
          (q42 : Rep q40.stage f q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q37 q40) :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q43 :); have q52 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → ChipScalar (q36 (q40.run (q45.run i)))) (q47 : Rep q45.stage u q46) =>
          have q48 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u (fun i => ⟨⟨PUnit.unit, q36 (q40.run (q45.run i))⟩, q41 (q45.run i)⟩) q46
          (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx q37 q40) q45)) (@Rep.reidx _ q8 _ f q41 q42 q45)) q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q40.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q37 q40) q45) :);
          have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q26 q8 (fun i => ⟨⟨⟨PUnit.unit, q36 (q40.run (q45.run i))⟩, q41 (q45.run i)⟩, q46 i⟩) q48 q50 :); (Transfer.doneBase q45.stage _ q51 :) :);
          (Transfer.discharge _ _ _ _ _ q44 q52 :) :); (Transfer.discharge _ _ _ _ _ q39 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q54 :)
        have q58 := Transfer.doneClose _ _ q56
        have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q69 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ChipScalar ρ.2) _ _ q9 :); have q68 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage u q12) => have q65 := (fun (q15 : Reidx q11.stage)
          (q16 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage v q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run
          (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q18 :); have q64 := (fun (q20 : Reidx q15.stage)
          (q21 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run (q20.run i)))))) (q22 : Rep q20.stage g q21) => have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩) (fun i => q5 (q11.run (q15.run (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q15) q20) :); have q25 := (@Transfer.Prog.models_push q20.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩) (fun i => q12 (q15.run (q20.run i))) q23
          (@Rep.reidx _ q14 _ u _ (@Rep.reidx _ q14 _ u q12 q13 q15) q20) :); have q27 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q14 q26 v
          (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩) (fun i => q16 (q20.run i)) q25 (@Rep.reidx _ q14 _ v q16 q17 q20) :);
          have q28 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q14 q26 v) g (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12
          (q15.run (q20.run i))⟩, q16 (q20.run i)⟩) q21 q27 q22 :); have q29 := (@Transfer.Prog.tr_readProp q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) × Gates ρ.1.1.1.2)
          (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (Stock.pre
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q14 q26 v) g) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12
          (q15.run (q20.run i))⟩, q16 (q20.run i)⟩, q21 i⟩) q28 :); have q63 := (fun (q30 : Reidx q20.stage) (q31 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run (q15.run
          (q20.run (q30.run i))))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q12 (q15.run (q20.run (q30.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q16
          (q20.run (q30.run i))) ∧ q21 (q30.run i) = Stock.post (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q16 (q20.run (q30.run i))) (Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run
          (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) (q12 (q15.run (q20.run (q30.run i)))))) => have q32 := (Rep.reidx (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q15) q20) q30 :);
          have q33 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩) (fun i => q5 (q11.run (q15.run (q20.run
          (q30.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20) q30)) q32 :);
          have q34 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩, q5 (q11.run
          (q15.run (q20.run (q30.run i))))⟩) (fun i => q12 (q15.run (q20.run (q30.run i)))) q33 (@Rep.reidx _ q14 _ u _ (@Rep.reidx _ q14 _ u _ (@Rep.reidx _ q14 _ u q12 q13 q15) q20) q30) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q56) _ q34 :); have q59 := (@Transfer.Prog.models_push q30.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q26 (Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q26 q8 q58) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run
          (q15.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q15.run (q20.run (q30.run i))))⟩, q12 (q15.run (q20.run (q30.run i)))⟩) (fun i => Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run
          (q15.run (q20.run (q30.run i))))) (q12 (q15.run (q20.run (q30.run i))))) q34 q57 :); have q60 := (@Transfer.Prog.tr_readProp q30.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2)
          (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 q26 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q26 q8 q58)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q15.run (q20.run (q30.run i))))⟩, q12 (q15.run
          (q20.run (q30.run i)))⟩, Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) (q12 (q15.run (q20.run (q30.run i))))⟩) q59 :);
          have q62 := (Transfer.finish _ _ q60 (fun (q61 : ShelfModel.Sample) => q0 (q31 q61)) :); (Transfer.doneBase q30.stage _ q62 :) :); (Transfer.dischargeProof _ _ _ h _ q29 q63 :) :); (Transfer.discharge _ _ _ _ _ q19 q64 :) :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
          have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q66 :); (Transfer.discharge _ _ _ _ _ q67 q65 :) :); (Transfer.discharge _ _ _ _ _ q10 q68 :) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q70 :); (Transfer.discharge _ _ _ _ _ q71 q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q72 :)
        exact Transfer.doneClose _ _ q74); clear p a u v f g sandwich h; intro p f u v g h); exact ⟨h.1,h.2.1,rfl⟩)]
  exact a.post (by (suffices q0 : ∀ {p : Stage} {f : Gates p} {u v : ChipScalar p} {g : Gates p}, Gate (Stage.stock p) f ∧ Scalar (Stage.stock p) u ∧ Scalar (Stage.stock p) v ∧ g = Stock.post (Stage.stock p) v (Stock.pre
                      (Stage.stock p) f u) → Gate (Stage.stock p) (Stock.pre (Stage.stock p) f u) ∧ Scalar (Stage.stock p) v ∧ g = Stock.post (Stage.stock p) v (Stock.pre (Stage.stock p) f u) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                       let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                       let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                       let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
                       let q26 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u
                       have q53 := fun (q32 : ShelfModel.Stage) => have q51 := (fun (q33 : ShelfModel.Sample → Stage) (q34 : Rep q32 p q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q33
                         (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q35 :); have q50 := (fun (q37 : Reidx q32) (q38 : (i : ShelfModel.Sample) → Gates (q33 (q37.run i)))
                         (q39 : Rep q37.stage f q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q33 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :);
                         have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q40 :); have q49 := (fun (q42 : Reidx q37.stage) (q43 : (i : ShelfModel.Sample) → ChipScalar (q33 (q37.run (q42.run i))))
                         (q44 : Rep q42.stage u q43) => have q45 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u (fun i => ⟨⟨PUnit.unit, q33 (q37.run
                         (q42.run i))⟩, q38 (q42.run i)⟩) q43 (@Transfer.Prog.models_push _ _ _ q8 q7 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
                         (Rep.reidx q34 q37) q42)) (@Rep.reidx _ q8 _ f q38 q39 q42)) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q33 (q37.run (q42.run i)))
                         (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q34 q37) q42) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q42.stage
                         ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q26 q8 (fun i => ⟨⟨⟨PUnit.unit, q33 (q37.run
                         (q42.run i))⟩, q38 (q42.run i)⟩, q43 i⟩) q45 q47 :); (Transfer.doneBase q42.stage _ q48 :) :); (Transfer.discharge _ _ _ _ _ q41 q49 :) :); (Transfer.discharge _ _ _ _ _ q36 q50 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stage) q51 :)
                       have q58 := Transfer.doneClose _ _ q53
                       let q59 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2) q26 q8 q58
                       let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 q59
                       have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q73 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                         (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q9 :); have q72 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run i))))
                         (q13 : Rep q11.stage u q12) => have q69 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage v q16) =>
                         have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
                         (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q18 :); have q68 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run
                         (q15.run (q20.run i)))))) (q22 : Rep q20.stage g q21) => have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run
                         (q20.run i))))⟩) (fun i => q5 (q11.run (q15.run (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
                         (Rep.reidx q3 q4) q11) q15) q20)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q15) q20) :); have q25 := (@Transfer.Prog.models_push q20.stage
                         ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩) (fun i => q12 (q15.run
                         (q20.run i))) q23 (@Rep.reidx _ q14 _ u _ (@Rep.reidx _ q14 _ u q12 q13 q15) q20) :); have q27 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
                         ChipScalar ρ.1.1.2) q14 q26 v (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩) (fun i => q16 (q20.run i)) q25
                         (@Rep.reidx _ q14 _ v q16 q17 q20) :); have q28 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8
                         (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q14 q26 v) g (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run
                         (q15.run (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩, q16 (q20.run i)⟩) q21 q27 q22 :); have q29 := (@Transfer.Prog.tr_readProp q20.stage
                         ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Scalar
                         (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2)) (Transfer.Prog.push
                         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
                         (fun ρ => ChipScalar ρ.1.1.2) q14 q26 v) g) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩, q16 (q20.run i)⟩, q21 i⟩) q28 :);
                         have q67 := (fun (q30 : Reidx q20.stage) (q31 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) ∧ Scalar
                         (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q12 (q15.run (q20.run (q30.run i)))) ∧ Scalar (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q16 (q20.run
                         (q30.run i))) ∧ q21 (q30.run i) = Stock.post (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q16 (q20.run (q30.run i))) (Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run
                         (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) (q12 (q15.run (q20.run (q30.run i)))))) => have q54 := (Rep.reidx (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _
                         (@Rep.reidx _ q8 _ f q5 q6 q11) q15) q20) q30 :); have q55 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run
                         (q30.run i)))))⟩) (fun i => q5 (q11.run (q15.run (q20.run (q30.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx
                         (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20) q30)) q54 :); have q56 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q24 u (fun i =>
                         ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩, q5 (q11.run (q15.run (q20.run (q30.run i))))⟩) (fun i => q12 (q15.run (q20.run (q30.run i)))) q55 (@Rep.reidx _ q14 _ u _ (@Rep.reidx _ q14 _ u _
                         (@Rep.reidx _ q14 _ u q12 q13 q15) q20) q30) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q56 :); have q60 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage)
                         (fun ρ => Gates ρ.2) q8 q7 q59 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩) (fun i => Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run
                         (q15.run (q20.run (q30.run i))))) (q12 (q15.run (q20.run (q30.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx
                         (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20) q30)) q57 :); have q62 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q61 v (fun i =>
                         ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩, Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) (q12 (q15.run
                         (q20.run (q30.run i))))⟩) (fun i => q16 (q20.run (q30.run i))) q60 (@Rep.reidx _ q14 _ v _ (@Rep.reidx _ q14 _ v q16 q17 q20) q30) :); have q63 := (@Transfer.Prog.models_push q30.stage
                         ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q61 v) g (fun i =>
                         ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩, Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) (q12 (q15.run
                         (q20.run (q30.run i))))⟩, q16 (q20.run (q30.run i))⟩) (fun i => q21 (q30.run i)) q62 (@Rep.reidx _ q8 _ g q21 q22 q30) :); have q64 := (@Transfer.Prog.tr_readProp q30.stage
                         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post
                         (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push
                         ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q14 q61 v) g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q30.run i)))))⟩, Stock.pre (Stage.stock (q2 (q4.run (q11.run
                         (q15.run (q20.run (q30.run i))))))) (q5 (q11.run (q15.run (q20.run (q30.run i))))) (q12 (q15.run (q20.run (q30.run i))))⟩, q16 (q20.run (q30.run i))⟩, q21 (q30.run i)⟩) q63 :); have q66 := (Transfer.finish _ _ q64
                         (fun (q65 : ShelfModel.Sample) => q0 (q31 q65)) :); (Transfer.doneBase q30.stage _ q66 :) :); (Transfer.dischargeProof _ _ _ h _ q29 q67 :) :); (Transfer.discharge _ _ _ _ _ q19 q68 :) :);
                         have q70 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                         have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q70 :); (Transfer.discharge _ _ _ _ _ q71 q69 :) :); (Transfer.discharge _ _ _ _ _ q10 q72 :) :); have q74 := (Transfer.Prog.models_push _
                         (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q74 :); (Transfer.discharge _ _ _ _ _ q75 q73 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q76 :)
                       exact Transfer.doneClose _ _ q78); clear p a u v f g sandwich h; intro p f u v g h); exact ⟨h.1.pre h.2.1,h.2.2⟩)

theorem corner (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) × Scope
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Gate (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ (delta% (delta% (delta% ρ.1).1).2) = onGate
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Scope
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Scope (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Gates
  (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p) f) g) Q) P))) :
    a.play g = (a.proj Q).comp ((a.play f).comp (a.proj P)) := by
  unfold proj
  apply a.sandwich
  (suffices q0 : ∀ {p : Stage} {f g : Gates p} {Q P : Scope p}, Gate (Stage.stock p) f ∧ g = onGate Q f P → Gate (Stage.stock p) f ∧ Scalar (Stage.stock p) (diag P) ∧ Scalar (Stage.stock p) (diag Q) ∧ g = Stock.post (Stage.stock p) (diag Q)
     (Stock.pre (Stage.stock p) f (diag P)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
      let q17 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f
      let q36 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
      have q37 := @proj._proof_1 p P
      let q38 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q17 q7 P) q36 q37
      let q41 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q36 q24 q38
      have q42 := @proj._proof_1 p Q
      let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q17 q7 Q) q36 q42
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q55 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Gates ρ.2) _ _ q9 :); have q54 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) => have q51 := (fun (q14 : Reidx q11.stage)
        (q15 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q14.run i))))) (q16 : Rep q14.stage Q q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run i))))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q18 :); have q50 := (fun (q20 : Reidx q14.stage)
        (q21 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q14.run (q20.run i)))))) (q22 : Rep q20.stage P q21) => have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩) (fun i => q5 (q11.run (q14.run (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q20) :); have q25 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
        (fun ρ => Gates ρ.1.2) q8 q24 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩) (fun i => q12 (q14.run (q20.run i))) q23 (@Rep.reidx _ q8 _ g _
        (@Rep.reidx _ q8 _ g q12 q13 q14) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q17 _ Q _ (fun i => q15 (q20.run i)) q25 (@Rep.reidx _ q17 _ Q q15 q16 q20) :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => Scope ρ.1.1.1.2) q17 _ P _ q21 q26 q22 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ ρ.1.1.2 = onGate ρ.1.2 ρ.1.1.1.2 ρ.2) _ _ q27 :); have q49 := (fun
        (q29 : Reidx q20.stage) (q30 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q14.run (q20.run (q29.run i))))))) (q5 (q11.run (q14.run (q20.run (q29.run i))))) ∧ q12 (q14.run (q20.run (q29.run i))) = onGate (q15
        (q20.run (q29.run i))) (q5 (q11.run (q14.run (q20.run (q29.run i))))) (q21 (q29.run i))) => have q31 := (Rep.reidx (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q5 q6 q11) q14) q20) q29 :);
        have q32 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))⟩) (fun i => q5 (q11.run (q14.run (q20.run
        (q29.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20) q29)) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q17 _ P _ (fun i => q21 (q29.run i)) q33 (Rep.reidx q22 q29) :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p P) _ q34 :); have q39 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q36 q24 q38 (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q29.run i))))⟩) (fun i => diag (q21 (q29.run i))) q32 q35 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p Q) _
        (@Transfer.Prog.models_push _ _ _ q17 q7 Q _ _ q33 (@Rep.reidx _ q17 _ Q _ (@Rep.reidx _ q17 _ Q q15 q16 q20) q29)) :); have q44 := (@Transfer.Prog.models_push q29.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q36 q41 q43 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q14.run (q20.run
        (q29.run i))))⟩, diag (q21 (q29.run i))⟩) (fun i => diag (q15 (q20.run (q29.run i)))) q39 q40 :); have q45 := (@Transfer.Prog.models_push q29.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
        ChipScalar ρ.1.1.2) q36 q41 q43) g (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q29.run i))))⟩, diag (q21 (q29.run i))⟩, diag (q15 (q20.run (q29.run i)))⟩)
        (fun i => q12 (q14.run (q20.run (q29.run i)))) q44 (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q12 q13 q14) q20) q29) :); have q46 := (@Transfer.Prog.tr_readProp q29.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar
        (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q8 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
        ChipScalar ρ.1.1.2) q36 q41 q43) g) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q29.run i))))⟩, diag (q21 (q29.run i))⟩, diag (q15 (q20.run (q29.run i)))⟩, q12
        (q14.run (q20.run (q29.run i)))⟩) q45 :); have q48 := (Transfer.finish _ _ q46 (fun (q47 : ShelfModel.Sample) => q0 (q30 q47)) :); (Transfer.doneBase q29.stage _ q48 :) :); (Transfer.dischargeProof _ _ _ h _ q28 q49 :) :);
        (Transfer.discharge _ _ _ _ _ q19 q50 :) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
        (Rep.reidx q3 q4) q11) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q52 :); (Transfer.discharge _ _ _ _ _ q53 q51 :) :); (Transfer.discharge _ _ _ _ _ q10 q54 :) :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q56 :); (Transfer.discharge _ _ _ _ _ q57 q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q58 :)
      exact Transfer.doneClose _ _ q60); clear p a P Q f g corner h; intro p f g Q P h)
  exact ⟨h.1,diag.scalar _,diag.scalar _,h.2⟩

private theorem sends {w : V ⟶ₕ V}
    (h : (a.proj (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ i => ¬(delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
      (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p) Q) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                        (q6 : Rep q4.stage Q q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                        have q8 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                        (fixed Stage) Transfer.Prog.empty p)) _ Q _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) _
                        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :);
                        have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q12 :);
                        (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                      exact Transfer.doneClose _ _ q16)))).comp (w.comp (a.proj P)) = 0) :
    w.image (a.view P) ≤ a.view Q := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [a.mem_not (P:=Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ i => ¬(delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
    (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) Q) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                           (q6 : Rep q4.stage Q q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q8 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                           (fixed Stage) Transfer.Prog.empty p)) _ Q _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ i =>
                           ¬ρ.2 i) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                           (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Scope ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                         exact Transfer.doneClose _ _ q16))) (by (suffices q0 : ∀ {p : Stage} {Q : Scope p} (i : Slot p), Q i ↔ ¬(fun i => ¬Q i) i from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                                                     have q23 := fun (q8 : ShelfModel.Stage) => have q21 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q18 := (fun (q11 : Reidx q8)
                                                                       (q12 : (i : ShelfModel.Sample) → Scope (q9 (q11.run i))) (q13 : Rep q11.stage Q q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                       (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Scope ρ.2) q7 _ Q _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ =>
                                                                       Slot ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) _ q7 _ q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                       (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q19 :);
                                                                       (Transfer.discharge _ _ _ _ _ q20 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q21 :)
                                                                     let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) Q
                                                                     have q28 := Transfer.doneClose _ _ q23
                                                                     have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q34 := (fun (q4 : Reidx q1)
                                                                       (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i))) (q6 : Rep q4.stage Q q5) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                       (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Scope ρ.2) q7 _ Q _ q5 q24 q6 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Scope ρ.1.2) q7 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) q27 q7 q28) _ (fun i i_1 =>
                                                                       ¬q5 i i_1) q25 q26 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i ↔ ¬ρ.2 i) _ _ q29 :); have q32 := (fun
                                                                       (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q30 q32) :) :);
                                                                       have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q36 := (Transfer.Prog.rep_readType _
                                                                       (fun ρ => Scope ρ.2) _ _ q35 :); (Transfer.discharge _ _ _ _ _ q36 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q37 :)
                                                                     exact Transfer.doneClose _ _ q39); clear p a P Q sends h hx; intro p Q); simp)]
  simpa [a.mem_view.mp hx] using Hom.congr h x

/-- A support law from momentum. -/
theorem play_missing (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Gate (Stage.stock
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ Missing (Stage.e (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (onGate (fun i =>
  ¬(delta% (delta% ρ.1).2) i) (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Scope
  (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g) Q) P))) :
    (a.play g).image (a.view P) ≤ a.view Q := by
  apply a.sends
  rw [← a.corner (g:=Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Stock.Table (Stage.stock
    (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => onGate (fun i => ¬(delta% (delta% (delta% ρ.1).1).2) i) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope
    (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
    (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) Q) g) P) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                          let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                          let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                          have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                            (q6 : Rep q4.stage Q q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage g q12) =>
                            have q24 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage P q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                            (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                            Scope ρ.2) q8 _ Q _ (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q20 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ =>
                            Gates ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8 q7 Q) g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩) (fun i => q12 (q15.run i)) q19
                            (Rep.reidx q13 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q8 _ P _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q18 :);
                            have q23 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate (fun i =>
                            ¬ρ.1.1.2 i) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) (fun ρ => Scope ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ =>
                            Gates ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8 q7 Q) g) P) q14 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩, q12
                            (q15.run i)⟩, q16 i⟩) q21 q22 :); (Transfer.doneBase q15.stage _ q23 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
                            (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :);
                            (Transfer.discharge _ _ _ _ _ q10 q27 :) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_readType _
                            (fun ρ => Scope ρ.2) _ _ q29 :); (Transfer.discharge _ _ _ _ _ q30 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q31 :)
                          exact Transfer.doneClose _ _ q33))) (by
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : Gates x11}, ∀ {x13 : Scope x11}, ∀ {x14 : Scope x11}, (Gate (Stage.stock x11) x12 ∧ Missing (Stage.e x11) (Stage.stock x11) (onGate (fun i => ¬x13 i) x12 x14)) → @And (Gate (Stage.stock x11) x12)
       (@Eq (Gates x11) (onGate (fun i => ¬x13 i) x12 x14) (onGate (fun i => ¬x13 i) x12 x14)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
        let q44 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q
        let q48 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) (fun ρ => Scope ρ.1.1.2) q14 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 g) P
        have q57 := fun (q25 : ShelfModel.Stage) => have q55 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
          (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q28 :); have q54 := (fun (q30 : Reidx q25) (q31 : (i : ShelfModel.Sample) → Scope (q26 (q30.run i)))
          (q32 : Rep q30.stage Q q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q27 q30) :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q33 :); have q53 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → Gates (q26 (q30.run (q35.run i)))) (q37 : Rep q35.stage g q36) =>
          have q50 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → Scope (q26 (q30.run (q35.run (q38.run i))))) (q40 : Rep q38.stage P q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q30) q35) q38 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run (q35.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
          Scope ρ.2) q14 _ Q _ (fun i => q31 (q35.run (q38.run i))) q42 (Rep.reidx (Rep.reidx q32 q35) q38) :); have q45 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 g
          (fun i => ⟨⟨PUnit.unit, q26 (q30.run (q35.run (q38.run i)))⟩, q31 (q35.run (q38.run i))⟩) (fun i => q36 (q38.run i)) q43 (Rep.reidx q37 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          Scope ρ.1.1.2) q14 _ P _ q39 q45 q40 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q42 :); have q49 := (@Transfer.Prog.fits q38.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate (fun i => ¬ρ.1.1.2 i) ρ.1.2 ρ.2) q48 q8 (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q30.run
          (q35.run (q38.run i)))⟩, q31 (q35.run (q38.run i))⟩, q36 (q38.run i)⟩, q39 i⟩) q46 q47 :); (Transfer.doneBase q38.stage _ q49 :) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26
          (q30.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q27 q30) q35) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q51 :); (Transfer.discharge _ _ _ _ _ q52 q50 :) :);
          (Transfer.discharge _ _ _ _ _ q34 q53 :) :); (Transfer.discharge _ _ _ _ _ q29 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q55 :)
        have q61 := Transfer.doneClose _ _ q57
        have q78 := fun (q63 : ShelfModel.Stage) => have q76 := (fun (q64 : ShelfModel.Sample → Stage) (q65 : Rep q63 p q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q64
          (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q66 :); have q75 := (fun (q68 : Reidx q63) (q69 : (i : ShelfModel.Sample) → Scope (q64 (q68.run i)))
          (q70 : Rep q68.stage Q q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q64 (q68.run i)) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q65 q68) :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q14 _ Q _ q69 q71 q70 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q71 :); have q74 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop)
          (fun ρ i => ¬ρ.2 i) _ q14 _ q72 q73 :); (Transfer.doneBase q68.stage _ q74 :) :); (Transfer.discharge _ _ _ _ _ q67 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type Stage) q76 :)
        have q80 := Transfer.doneClose _ _ q78
        have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q91 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scope ρ.2) _ _ q9 :); have q90 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage Q q12) => have q87 := (fun (q15 : Reidx q11.stage)
          (q16 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage P q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2
          (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ Q _ (fun i => q12 (q15.run i)) q19
          (Rep.reidx q13 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ q16 q20 q17 :); have q22 := (@Transfer.Prog.tr_readProp q15.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Missing (Stage.e ρ.1.1.1.2) (Stage.stock ρ.1.1.1.2) (onGate (fun i => ¬ρ.1.2 i) ρ.1.1.2 ρ.2))
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q14 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) Q) P) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩) q21 :); have q86 := (fun (q23 : Reidx q15.stage)
          (q24 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) ∧ Missing (Stage.e (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (Stage.stock (q2 (q4.run
          (q11.run (q15.run (q23.run i)))))) (onGate (fun i_1 => ¬q12 (q15.run (q23.run i)) i_1) (q5 (q11.run (q15.run (q23.run i)))) (q16 (q23.run i)))) => have q58 := (@Transfer.Prog.models_push q23.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, q12 (q15.run (q23.run i))⟩) (fun i => q5 (q11.run (q15.run (q23.run i))))
          (@Transfer.Prog.models_push _ _ _ q14 q7 Q _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23))
          (@Rep.reidx _ q14 _ Q _ (Rep.reidx q13 q15) q23)) (@Rep.reidx _ q8 _ g _ (Rep.reidx (Rep.reidx q6 q11) q15) q23) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ (fun i => q16 (q23.run i)) q58
          (@Rep.reidx _ q14 _ P q16 q17 q23) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q59 :); have q62 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          Gates ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate (fun i => ¬ρ.1.1.2 i) ρ.1.2 ρ.2) q48 q8 q61) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, q5 (q11.run (q15.run (q23.run i)))⟩) (fun i => onGate (fun i_1 => ¬q12
          (q15.run (q23.run i)) i_1) (q5 (q11.run (q15.run (q23.run i)))) (q16 (q23.run i))) (@Transfer.Prog.models_push _ _ _ q8 q7 g _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23)) (@Rep.reidx _ q8 _ g _ (Rep.reidx (Rep.reidx q6 q11) q15) q23)) q60 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _
          (@Transfer.Prog.models_push _ _ _ q14 q7 Q _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23))
          (@Rep.reidx _ q14 _ Q _ (Rep.reidx q13 q15) q23)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ i =>
          ¬ρ.2 i) q44 q14 q80) _ (fun i i_1 => ¬q12 (q15.run (q23.run i)) i_1) q62 q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.1.2) q14 _ P _ (fun i => q16 (q23.run i)) q81 (@Rep.reidx _ q14 _ P q16 q17 q23) :);
          have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ ρ.1.1.2 = onGate ρ.1.2 ρ.1.1.1.2 ρ.2) _ _ q82 :); have q85 := (Transfer.finish _ _ q83 (fun (q84 : ShelfModel.Sample) => q0
          (q24 q84)) :); (Transfer.doneBase q23.stage _ q85 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q86 :) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q88 :); (Transfer.discharge _ _ _ _ _ q89 q87 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q90 :) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q92 :); (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q94 :)
        exact Transfer.doneClose _ _ q96); clear p a P Q g play_missing h; intro p g Q P h); exact ⟨h.1,rfl⟩)]
  apply a.silent
  (suffices q0 : ∀ {p : Stage} {g : Gates p} {Q P : Scope p}, Gate (Stage.stock p) g ∧ Missing (Stage.e p) (Stage.stock p) (onGate (fun i => ¬Q i) g P) → Gate (Stage.stock p) (onGate (fun i => ¬Q i) g P) ∧ Missing (Stage.e p)
     (Stage.stock p) (onGate (fun i => ¬Q i) g P) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
      let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      let q44 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q
      let q48 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) (fun ρ => Scope ρ.1.1.2) q14 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 g) P
      have q57 := fun (q25 : ShelfModel.Stage) => have q55 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q26
        (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q28 :); have q54 := (fun (q30 : Reidx q25) (q31 : (i : ShelfModel.Sample) → Scope (q26 (q30.run i)))
        (q32 : Rep q30.stage Q q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q27 q30) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q33 :); have q53 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → Gates (q26 (q30.run (q35.run i)))) (q37 : Rep q35.stage g q36) => have q50 := (fun
        (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → Scope (q26 (q30.run (q35.run (q38.run i))))) (q40 : Rep q38.stage P q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q30) q35) q38 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run (q35.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q14 _ Q _ (fun i => q31 (q35.run (q38.run i))) q42 (Rep.reidx (Rep.reidx q32 q35) q38) :); have q45 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 g
        (fun i => ⟨⟨PUnit.unit, q26 (q30.run (q35.run (q38.run i)))⟩, q31 (q35.run (q38.run i))⟩) (fun i => q36 (q38.run i)) q43 (Rep.reidx q37 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.1.1.2) q14 _ P _ q39 q45 q40 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q42 :); have q49 := (@Transfer.Prog.fits q38.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate (fun i => ¬ρ.1.1.2 i) ρ.1.2 ρ.2) q48 q8 (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q30.run
        (q35.run (q38.run i)))⟩, q31 (q35.run (q38.run i))⟩, q36 (q38.run i)⟩, q39 i⟩) q46 q47 :); (Transfer.doneBase q38.stage _ q49 :) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26
        (q30.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q27 q30) q35) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q51 :); (Transfer.discharge _ _ _ _ _ q52 q50 :) :);
        (Transfer.discharge _ _ _ _ _ q34 q53 :) :); (Transfer.discharge _ _ _ _ _ q29 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q55 :)
      have q61 := Transfer.doneClose _ _ q57
      have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q71 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scope ρ.2) _ _ q9 :); have q70 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage Q q12) => have q67 := (fun (q15 : Reidx q11.stage)
        (q16 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage P q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i))))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run
        (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ Q _ (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ q16 q20 q17 :); have q22 := (@Transfer.Prog.tr_readProp q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Scope ρ.1.1.2)
        (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Missing (Stage.e ρ.1.1.1.2) (Stage.stock ρ.1.1.1.2) (onGate (fun i => ¬ρ.1.2 i) ρ.1.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2)
        (fun ρ => Scope ρ.1.1.2) q14 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) Q) P) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
        (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩, q12 (q15.run i)⟩, q16 i⟩) q21 :); have q66 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q15.run
        (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) ∧ Missing (Stage.e (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (onGate (fun i_1 => ¬q12 (q15.run (q23.run i)) i_1)
        (q5 (q11.run (q15.run (q23.run i)))) (q16 (q23.run i)))) => have q58 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 g (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run
        (q15.run (q23.run i))))⟩, q12 (q15.run (q23.run i))⟩) (fun i => q5 (q11.run (q15.run (q23.run i)))) (@Transfer.Prog.models_push _ _ _ q14 q7 Q _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23)) (@Rep.reidx _ q14 _ Q _ (Rep.reidx q13 q15) q23)) (@Rep.reidx _ q8 _ g _ (Rep.reidx (Rep.reidx q6 q11) q15) q23) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ (fun i => q16 (q23.run i)) q58 (@Rep.reidx _ q14 _ P q16 q17 q23) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q59 :);
        have q62 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table
        (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate (fun i => ¬ρ.1.1.2 i) ρ.1.2 ρ.2) q48 q8 q61) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩) (fun i => onGate (fun i_1 => ¬q12 (q15.run (q23.run i)) i_1) (q5 (q11.run
        (q15.run (q23.run i)))) (q16 (q23.run i))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23)) q60 :);
        have q63 := (@Transfer.Prog.tr_readProp q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gate (Stage.stock ρ.1.2) ρ.2 ∧ Missing (Stage.e ρ.1.2) (Stage.stock ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
        (fun ρ => Gates ρ.2) q8 q7 (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate (fun i =>
        ¬ρ.1.1.2 i) ρ.1.2 ρ.2) q48 q8 q61)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, onGate (fun i_1 => ¬q12 (q15.run (q23.run i)) i_1) (q5 (q11.run (q15.run (q23.run i)))) (q16 (q23.run i))⟩) q62 :);
        have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 (q24 q64)) :); (Transfer.doneBase q23.stage _ q65 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q66 :) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q68 :);
        (Transfer.discharge _ _ _ _ _ q69 q67 :) :); (Transfer.discharge _ _ _ _ _ q10 q70 :) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q72 :); (Transfer.discharge _ _ _ _ _ q73 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q74 :)
      exact Transfer.doneClose _ _ q76); clear p a P Q g play_missing h; intro p g Q P h)
  exact ⟨(h.1.pre (diag.scalar _)).post (diag.scalar _),h.2⟩

theorem play_sends
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Gate (Stage.stock
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ ∀ (j i : (Stage.stock (delta% (delta% (delta% (delta% ρ.1).1).1).2)).slot) (y : (Stage.stock
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)).Y), (delta% (delta% (delta% ρ.1).1).2) j i y ≠ 0 → (delta% (delta% ρ.1).2) i → (delta% ρ.2) j) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope
      (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
      (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) g) P) Q))) :
    (a.play g).image (a.view P) ≤ a.view Q := by
  apply a.play_missing
  (suffices q0 : ∀ {p : Stage} {g : Gates p} {P Q : Scope p}, (Gate (Stage.stock p) g ∧ ∀ (j i : (Stage.stock p).slot) (y : (Stage.stock p).Y), g j i y ≠ 0 → P i → Q j) → Gate (Stage.stock p) g ∧ Missing (Stage.e p) (Stage.stock p) (onGate
     (fun i => ¬Q i) g P) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q13 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scope ρ.2) _ _ q8 :); have q34 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q10.run i)))) (q12 : Rep q10.stage P q11) => have q31 := (fun (q14 : Reidx q10.stage)
        (q15 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q10.run (q14.run i))))) (q16 : Rep q14.stage Q q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run (q14.run i))))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q14) :); have q18 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType
        ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7) q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q14.run i)))⟩) (fun i => q5 (q10.run (q14.run i))) q17 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q5 q6 q10) q14) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q13 _ P _ (fun i => q11 (q14.run i)) q18 (Rep.reidx q12 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q13 _ Q _ q15 q19 q16 :);
        have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot) (y : (Stage.stock ρ.1.1.1.2).Y), ρ.1.1.2 j i y ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q20 :); have q30 := (fun
        (q22 : Reidx q14.stage) (q23 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q10.run (q14.run (q22.run i)))))) (q5 (q10.run (q14.run (q22.run i)))) ∧ ∀ (j i_1 : (Stage.stock (q2 (q4.run (q10.run (q14.run
        (q22.run i)))))).slot) (y : (Stage.stock (q2 (q4.run (q10.run (q14.run (q22.run i)))))).Y), q5 (q10.run (q14.run (q22.run i))) j i_1 y ≠ 0 → q11 (q14.run (q22.run i)) i_1 → q15 (q22.run i) j) =>
        have q24 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7) q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q14.run
        (q22.run i))))⟩) (fun i => q5 (q10.run (q14.run (q22.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q14) q22))
        (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q5 q6 q10) q14) q22) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q13 _ Q _ (fun i => q15 (q22.run i)) q24 (@Rep.reidx _ q13 _ Q q15 q16 q22) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q13 _ P _ (fun i => q11 (q14.run (q22.run i))) q25 (@Rep.reidx _ q13 _ P _ (Rep.reidx q12 q14) q22) :); have q27 := (@Transfer.Prog.tr_readProp q22.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Missing (Stage.e ρ.1.1.1.2) (Stage.stock ρ.1.1.1.2) (onGate (fun i => ¬ρ.1.2 i) ρ.1.1.2 ρ.2))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q13 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7) q7 g) Q) P) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q14.run (q22.run i))))⟩, q5 (q10.run (q14.run
        (q22.run i)))⟩, q15 (q22.run i)⟩, q11 (q14.run (q22.run i))⟩) q26 :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0 (q23 q28)) :); (Transfer.doneBase q22.stage _ q29 :) :);
        (Transfer.dischargeProof _ _ _ h _ q21 q30 :) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q32 :); (Transfer.discharge _ _ _ _ _ q33 q31 :) :); (Transfer.discharge _ _ _ _ _ q9 q34 :) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q36 :); (Transfer.discharge _ _ _ _ _ q37 q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q38 :)
      exact Transfer.doneClose _ _ q40); clear p a P Q g play_sends h; intro p g P Q h)
  refine ⟨h.1,?_⟩
  intro z x y _ _ _ _ _ _ _ _
  rw [onGate_eval]
  split
  · rename_i e; by_contra k
    exact e.2 (h.2 _ _ _ k e.1)
  rfl

theorem chip_sends
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Scalar (Stage.stock
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2) ∧ ∀ (j i : (Stage.stock
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)).slot), (delta% (delta% (delta% ρ.1).1).2) j i ≠ 0 → (delta% (delta% ρ.1).2) i → (delta% ρ.2) j) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × Scope
      (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
      (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
      (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) P) Q))) :
    (a.chip u).image (a.view P) ≤ a.view Q := by
  apply a.sends
  unfold proj
  rw [← a.chip_mul (w:=Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Stock.Scalar (Stage.stock (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Stock.mul
    (Stage.stock (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) (diag (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2))
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) u) P) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                            let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                            have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
                              (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                              have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q9 :); have q19 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) =>
                              have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                              have q15 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => q5 (q11.run i)) q14
                              (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7) _ P _ q12 q15 q13 :);
                              have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q14 :); have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × Scope ρ.1.2) (fun ρ =>
                              Stock.Scalar (Stage.stock ρ.1.1.2)) (fun ρ => Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => Scope ρ.1.2)
                              (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u) P) q8 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                              (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :); (Transfer.discharge _ _ _ _ _ q10 q19 :) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                              (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q21 :); (Transfer.discharge _ _ _ _ _ q22 q20 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q23 :)
                            exact Transfer.doneClose _ _ q25))) (by
    (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : ChipScalar x11}, ∀ {x13 : Scope x11}, ∀ {x14 : Scope x11}, (Scalar (Stage.stock x11) x12 ∧ ∀ (j i : (Stage.stock x11).slot), x12 j i ≠ 0 → x13 i → x14 j) → @And (Scalar (Stage.stock x11) x12)
       (@And (Scalar (Stage.stock x11) (diag x13)) (@Eq (ChipScalar x11) (Stock.mul (Stage.stock x11) x12 (diag x13)) (Stock.mul (Stage.stock x11) x12 (diag x13)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
        let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
        have q27 := @proj._proof_1 p P
        let q28 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 P) q8 q27
        let q47 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => Scope ρ.1.2) q14 q26 P
        have q53 := fun (q30 : ShelfModel.Stage) => have q51 := (fun (q31 : ShelfModel.Sample → Stage) (q32 : Rep q30 p q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q31
          (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q33 :); have q50 := (fun (q35 : Reidx q30) (q36 : (i : ShelfModel.Sample) → ChipScalar (q31 (q35.run i)))
          (q37 : Rep q35.stage u q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q31 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q32 q35) :);
          have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q38 :); have q49 := (fun (q40 : Reidx q35.stage) (q41 : (i : ShelfModel.Sample) → Scope (q31 (q35.run (q40.run i)))) (q42 : Rep q40.stage P q41) =>
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q31 (q35.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q32 q35) q40) :);
          have q44 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q31 (q35.run (q40.run i))⟩) (fun i => q36 (q40.run i)) q43 (Rep.reidx q37 q40) :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ q41 q44 q42 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q43 :); have q48 := (@Transfer.Prog.fits q40.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × Scope ρ.1.2) (fun ρ => Stock.Scalar (Stage.stock ρ.1.1.2)) (fun ρ => Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)) q47 q8 (fun i => ⟨⟨⟨PUnit.unit, q31 (q35.run
          (q40.run i))⟩, q36 (q40.run i)⟩, q41 i⟩) q45 q46 :); (Transfer.doneBase q40.stage _ q48 :) :); (Transfer.discharge _ _ _ _ _ q39 q49 :) :); (Transfer.discharge _ _ _ _ _ q34 q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Stage) q51 :)
        have q57 := Transfer.doneClose _ _ q53
        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q9 :); have q66 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) => have q63 := (fun
          (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage Q q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
          (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ (fun i => q12
          (q15.run i)) q19 (Rep.reidx q13 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ Q _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar
          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot), ρ.1.1.2 j i ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q21 :); have q62 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q4.run
          (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) ∧ ∀ (j i_1 : (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))).slot), q5 (q11.run (q15.run (q23.run i))) j i_1 ≠ 0 → q12 (q15.run
          (q23.run i)) i_1 → q16 (q23.run i) j) => have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p P) _ (@Transfer.Prog.models_push _ _ _ q14 q7 P _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23)) (@Rep.reidx _ q14 _ P _ (Rep.reidx q13 q15) q23)) :); have q29 := (@Transfer.Prog.models_push q23.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q26 q28 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, q5 (q11.run (q15.run (q23.run i)))⟩) (fun i => diag (q12 (q15.run
          (q23.run i)))) (@Transfer.Prog.models_push _ _ _ q8 q7 u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23))
          (@Rep.reidx _ q8 _ u _ (Rep.reidx (Rep.reidx q6 q11) q15) q23)) q25 :); have q54 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run
          (q15.run (q23.run i))))⟩) (fun i => q5 (q11.run (q15.run (q23.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q15) q23)) (@Rep.reidx _ q8 _ u _ (Rep.reidx (Rep.reidx q6 q11) q15) q23) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ (fun i => q12 (q15.run (q23.run i))) q54 (Rep.reidx
          (Rep.reidx q13 q15) q23) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q55 :); have q58 := (@Transfer.Prog.models_push q23.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q26 q28)
          (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × Scope ρ.1.2) (fun ρ => Stock.Scalar (Stage.stock ρ.1.1.2)) (fun ρ => Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)) q47 q8 q57) (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, q5 (q11.run (q15.run (q23.run i)))⟩, diag (q12 (q15.run (q23.run i)))⟩) (fun i => Stock.mul (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (q5 (q11.run
          (q15.run (q23.run i)))) (diag (q12 (q15.run (q23.run i))))) q29 q56 :); have q59 := (@Transfer.Prog.tr_readProp q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2)
          (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q26 q28)
          (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × Scope ρ.1.2) (fun ρ => Stock.Scalar (Stage.stock ρ.1.1.2)) (fun ρ => Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)) q47 q8 q57)) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, q5 (q11.run (q15.run (q23.run i)))⟩, diag (q12 (q15.run (q23.run i)))⟩, Stock.mul (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run
          (q23.run i)))) (diag (q12 (q15.run (q23.run i))))⟩) q58 :); have q61 := (Transfer.finish _ _ q59 (fun (q60 : ShelfModel.Sample) => q0 (q24 q60)) :); (Transfer.doneBase q23.stage _ q61 :) :);
          (Transfer.dischargeProof _ _ _ h _ q22 q62 :) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
          (Rep.reidx q3 q4) q11) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q64 :); (Transfer.discharge _ _ _ _ _ q65 q63 :) :); (Transfer.discharge _ _ _ _ _ q10 q66 :) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q68 :);
          (Transfer.discharge _ _ _ _ _ q69 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q70 :)
        exact Transfer.doneClose _ _ q72); clear p a P Q u chip_sends h; intro p u P Q h); exact ⟨h.1,diag.scalar _,rfl⟩)]
  rw [← a.chip_zero (u:=Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2)
                               (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q7 :)
                             exact Transfer.doneClose _ _ q9))) (by (suffices q0 : ∀ {x11 : Stage}, @Eq (ChipScalar x11) 0 0 from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                        let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q9
                                                                        have q15 := fun (q5 : ShelfModel.Stage) => have q13 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stage) (fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q8 :);
                                                                          have q12 := (@Transfer.Prog.fits q5 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q9 q10 (fun i => ⟨PUnit.unit, q6 i⟩) q8 q11 :);
                                                                          (Transfer.doneBase q5 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q13 :)
                                                                        have q17 := Transfer.doneClose _ _ q15
                                                                        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q4 :);
                                                                          have q18 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q10 q9 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                          ChipScalar ρ.2) (fun ρ => 0) q9 q10 q17) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => 0) q4 q16 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 = 0) _ _ q18 :);
                                                                          have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => @q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                                        exact Transfer.doneClose _ _ q24); clear p a P Q u chip_sends h; intro p); rfl)]
  symm
  apply a.chip_mul
  (suffices q0 : ∀ {x11 : Stage}, ∀ {x12 : ChipScalar x11}, ∀ {x13 : Scope x11}, ∀ {x14 : Scope x11}, (Scalar (Stage.stock x11) x12 ∧ ∀ (j i : (Stage.stock x11).slot), x12 j i ≠ 0 → x13 i → x14 j) → @And (Scalar (Stage.stock x11) (diag
     fun i => ¬x14 i)) (@And (Scalar (Stage.stock x11) (Stock.mul (Stage.stock x11) x12 (diag x13))) (@Eq (ChipScalar x11) 0 (Stock.mul (Stage.stock x11) (diag fun i => ¬x14 i) (Stock.mul (Stage.stock x11) x12 (diag x13))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
      let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q
      have q41 := fun (q26 : ShelfModel.Stage) => have q39 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q27
        (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q29 :); have q38 := (fun (q31 : Reidx q26) (q32 : (i : ShelfModel.Sample) → Scope (q27 (q31.run i)))
        (q33 : Rep q31.stage Q q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q27 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q28 q31) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q14 _ Q _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop)
        (fun ρ i => ¬ρ.2 i) _ q14 _ q35 q36 :); (Transfer.doneBase q31.stage _ q37 :) :); (Transfer.discharge _ _ _ _ _ q30 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q39 :)
      have q42 := Transfer.doneClose _ _ q41
      let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) q25 q14 q42
      have q49 := @proj._proof_1 p q43
      let q50 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 q43) q8 q49
      let q69 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u) P
      have q75 := fun (q52 : ShelfModel.Stage) => have q73 := (fun (q53 : ShelfModel.Sample → Stage) (q54 : Rep q52 p q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q53
        (@Transfer.Prog.models_empty q52) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q55 :); have q72 := (fun (q57 : Reidx q52) (q58 : (i : ShelfModel.Sample) → ChipScalar (q53 (q57.run i)))
        (q59 : Rep q57.stage u q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q53 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q54 q57) :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q60 :); have q71 := (fun (q62 : Reidx q57.stage) (q63 : (i : ShelfModel.Sample) → Scope (q53 (q57.run (q62.run i)))) (q64 : Rep q62.stage P q63) =>
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q53 (q57.run (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q54 q57) q62) :);
        have q66 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q53 (q57.run (q62.run i))⟩) (fun i => q58 (q62.run i)) q65 (Rep.reidx q59 q62) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ q63 q66 q64 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q65 :); have q70 := (@Transfer.Prog.fits q62.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × Scope ρ.1.2) (fun ρ => Stock.Scalar (Stage.stock ρ.1.1.2)) (fun ρ => Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)) q69 q8 (fun i => ⟨⟨⟨PUnit.unit, q53 (q57.run
        (q62.run i))⟩, q58 (q62.run i)⟩, q63 i⟩) q67 q68 :); (Transfer.doneBase q62.stage _ q70 :) :); (Transfer.discharge _ _ _ _ _ q61 q71 :) :); (Transfer.discharge _ _ _ _ _ q56 q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type Stage) q73 :)
      let q77 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 q50
      have q78 := Transfer.doneClose _ _ q75
      let q79 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × Scope ρ.1.2) (fun ρ => Stock.Scalar (Stage.stock ρ.1.1.2)) (fun ρ => Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)) q69 q8 q78
      have q89 := fun (q81 : ShelfModel.Stage) => have q87 := (fun (q82 : ShelfModel.Sample → Stage) (q83 : Rep q81 p q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q82
        (@Transfer.Prog.models_empty q81) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q81 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q7 q8
        (fun i => ⟨PUnit.unit, q82 i⟩) q84 q85 :); (Transfer.doneBase q81 _ q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type Stage) q87 :)
      have q91 := Transfer.doneClose _ _ q89
      have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q101 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → ChipScalar (q2 (q4.run i)))
        (q6 : Rep q4.stage u q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _
        (fun ρ => Scope ρ.2) _ _ q9 :); have q100 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) => have q97 := (fun (q15 : Reidx q11.stage)
        (q16 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage Q q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i))))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8 q7 u (fun i => ⟨PUnit.unit, q2
        (q4.run (q11.run (q15.run i)))⟩) (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ (fun i => q12 (q15.run i)) q19
        (Rep.reidx q13 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ Q _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar
        (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot), ρ.1.1.2 j i ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q21 :); have q96 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Scalar (Stage.stock (q2 (q4.run
        (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) ∧ ∀ (j i_1 : (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))).slot), q5 (q11.run (q15.run (q23.run i))) j i_1 ≠ 0 → q12 (q15.run
        (q23.run i)) i_1 → q16 (q23.run i) j) => have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _ (@Transfer.Prog.models_push _ _ _ q14 q7 Q _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23)) (@Rep.reidx _ q14 _ Q q16 q17 q23)) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Scope ρ.2) q14 _ q43 _ (fun i i_1 => ¬q16 (q23.run i) i_1) q46 q44 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p q43) _ q47 :); have q51 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Stage)
        (fun ρ => ChipScalar ρ.2) q8 q7 q50 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩) (fun i => diag fun i_1 => ¬q16 (q23.run i) i_1) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q23)) q48 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _
        (@Transfer.Prog.models_push _ _ _ q14 _ P _ _ (@Transfer.Prog.models_push _ _ _ q8 q7 u _ _ q46 (@Rep.reidx _ q8 _ u _ (Rep.reidx (Rep.reidx q6 q11) q15) q23)) (@Rep.reidx _ q14 _ P _ (Rep.reidx q13 q15) q23)) :);
        have q80 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q77 q79 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, diag fun i_1 => ¬q16
        (q23.run i) i_1⟩) (fun i => Stock.mul (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) (diag (q12 (q15.run (q23.run i))))) q51 q76 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q89) _ q46 :); have q92 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q77 q79) (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q7 q8 q91) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run
        (q15.run (q23.run i))))⟩, diag fun i_1 => ¬q16 (q23.run i) i_1⟩, Stock.mul (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) (diag (q12 (q15.run (q23.run i))))⟩) (fun i =>
        0) q80 q90 :); have q93 := (@Transfer.Prog.tr_readProp q23.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar
        (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q8
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q8 q77 q79) (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q7 q8 q91)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q23.run i))))⟩, diag fun i_1 => ¬q16 (q23.run i) i_1⟩, Stock.mul (Stage.stock (q2 (q4.run (q11.run (q15.run (q23.run i)))))) (q5 (q11.run (q15.run (q23.run i)))) (diag (q12 (q15.run
        (q23.run i))))⟩, 0⟩) q92 :); have q95 := (Transfer.finish _ _ q93 (fun (q94 : ShelfModel.Sample) => q0 (q24 q94)) :); (Transfer.doneBase q23.stage _ q95 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q96 :) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q99 := (Transfer.Prog.rep_readType _
        (fun ρ => Scope ρ.2) _ _ q98 :); (Transfer.discharge _ _ _ _ _ q99 q97 :) :); (Transfer.discharge _ _ _ _ _ q10 q100 :) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q102 :); (Transfer.discharge _ _ _ _ _ q103 q101 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q104 :)
      exact Transfer.doneClose _ _ q106); clear p a P Q u chip_sends h; intro p u P Q h)
  refine ⟨diag.scalar _,h.1.mul (diag.scalar _),?_⟩
  funext z x
  rw [diag.left,diag.right]
  split_ifs with hz hx <;> try rfl
  symm
  change u z x = 0
  by_contra k
  exact hz (h.2 _ _ k hx)

/-- If f, projected to a mask at output, agrees on P with some
ready gate, then f acts monically on P. -/
theorem test_ready (P : Window p) (f : GatesH p)
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Gate (Stage.stock (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) ∧ ∃ g Q, Ready (Stage.e
      (delta% (delta% (delta% ρ.1).1).2)) (Stage.stock (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% (delta% ρ.1).1).2).L⁻¹ g ∧ onGate Q (delta% (delta% ρ.1).2) (delta% ρ.2) = Stock.pre (Stage.stock
      (delta% (delta% (delta% ρ.1).1).2)) g (diag (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
      Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
      (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) P))) :
    a.view P ⊓ (a.play f).ker = ⊥ := by
  obtain ⟨g,Q,e⟩ : ∃ (g : GatesH p) (Q : Window p),
      (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2)) × Scope (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ =>
         Ready (Stage.e (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).L⁻¹
         (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∧ onGate (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2) = Stock.pre (Stage.stock (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
         (delta% (delta% (delta% (delta% ρ.1).1).1).2) (diag (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) × Gates (delta% (delta% (delta% ρ.1).1).2))
        (fun ρ => Scope (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => Gates (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
        (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2))
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates
        (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) g) Q) f) P)) := by
    (suffices q0 : ∀ {p : Stage} (f : Gates p) (P : Scope p), (Gate (Stage.stock p) f ∧ ∃ (g : Stock.Table (Stage.stock p)) (Q : Scope p), Ready (Stage.e p) (Stage.stock p) p.L⁻¹ g ∧ onGate Q f P = Stock.pre (Stage.stock p) g
       (diag P)) → ∃ (g : Gates p) (Q : Scope p), Ready (Stage.e p) (Stage.stock p) p.L⁻¹ g ∧ onGate Q f P = Stock.pre (Stage.stock p) g (diag P) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
        have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scope ρ.2) _ _ q9 :); have q47 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => q5 (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ q12 q16 q13 :);
          have q18 := (@Transfer.Prog.tr_readProp q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.2) ρ.1.2 ∧ ∃ g Q, Ready (Stage.e ρ.1.1.2)
          (Stage.stock ρ.1.1.2) ρ.1.1.2.L⁻¹ g ∧ onGate Q ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.2) g (diag ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f) P) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q17 :); have q46 := (fun (q19 : Reidx q11.stage) (q20 : ∀ (i : ShelfModel.Sample), Gate
          (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) (q5 (q11.run (q19.run i))) ∧ ∃ g Q, Ready (Stage.e (q2 (q4.run (q11.run (q19.run i))))) (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) (q2 (q4.run (q11.run
          (q19.run i)))).L⁻¹ g ∧ onGate Q (q5 (q11.run (q19.run i))) (q12 (q19.run i)) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) g (diag (q12 (q19.run i)))) => have q39 := (fun (q21 : GatesH p) (q22 : Reidx q19.stage)
          (q23 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q19.run (q22.run i)))))) (q24 : Rep q22.stage q21 q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) q22 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q19.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _
          (fun ρ => Scope ρ.2) _ _ q26 :); have q37 := (fun (q28 : Window p) (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q19.run (q22.run (q29.run i))))))) (q31 : Rep q29.stage q28 q30) =>
          have q32 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 q21 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q22.run (q29.run i)))))⟩) (fun i => q23 (q29.run i))
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ q25 q29)) (@Rep.reidx _ q8 _ q21 q23 q24 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Scope ρ.1.2) q14 _ q28 _ q30 q32 q31 :); have q34 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 q21) q28) f (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q22.run
          (q29.run i)))))⟩, q23 (q29.run i)⟩, q30 i⟩) (fun i => q5 (q11.run (q19.run (q22.run (q29.run i))))) q33 (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (Rep.reidx q6 q11) q19) q22) q29) :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.1.2) q14 _ P _ (fun i => q12 (q19.run (q22.run (q29.run i)))) q34 (@Rep.reidx _ q14 _ P _ (@Rep.reidx _ q14 _ P _ (@Rep.reidx _ q14 _ P q12 q13 q19) q22) q29) :);
          (@Transfer.Prog.tr_readProp q29.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) × Scope ρ.1.1.1.2) (fun ρ => Ready (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.1.2.L⁻¹ ρ.1.1.1.2 ∧ onGate ρ.1.1.2 ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 (diag ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Scope ρ.1.1.1.2) q14 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 q21) q28) f) P) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run
          (q19.run (q22.run (q29.run i)))))⟩, q23 (q29.run i)⟩, q30 i⟩, q5 (q11.run (q19.run (q22.run (q29.run i))))⟩, q12 (q19.run (q22.run (q29.run i)))⟩) q35 :) :); (@Transfer.tr_ex q22.stage q14 (fun i => Scope (q2 (q4.run (q11.run
          (q19.run (q22.run i)))))) (fun Q => Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) × Scope ρ.1.1.1.2) (fun ρ => Ready (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.1.2.L⁻¹ ρ.1.1.1.2 ∧ onGate ρ.1.1.2 ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 (diag ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Scope ρ.1.1.1.2) q14 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 q21) Q) f) P)) (fun i Q => Ready (Stage.e (q2 (q4.run (q11.run
          (q19.run (q22.run i)))))) (Stage.stock (q2 (q4.run (q11.run (q19.run (q22.run i)))))) (q2 (q4.run (q11.run (q19.run (q22.run i))))).L⁻¹ (q23 i) ∧ onGate Q (q5 (q11.run (q19.run (q22.run i)))) (q12 (q19.run
          (q22.run i))) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q19.run (q22.run i)))))) (q23 i) (diag (q12 (q19.run (q22.run i))))) q27 q37 :) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
          (fun i => q2 (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q40 :);
          have q42 := (@Transfer.tr_ex q19.stage q8 (fun i => Gates (q2 (q4.run (q11.run (q19.run i))))) (fun g => ∃ Q, Transfer.Prog.readProp
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) × Scope ρ.1.1.1.2) (fun ρ => Ready (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.1.2.L⁻¹ ρ.1.1.1.2 ∧ onGate ρ.1.1.2 ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 (diag ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Scope ρ.1.1.1.2) q14 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) Q) f) P)) (fun i g => ∃ Q, Ready (Stage.e (q2 (q4.run (q11.run
          (q19.run i))))) (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) (q2 (q4.run (q11.run (q19.run i)))).L⁻¹ g ∧ onGate Q (q5 (q11.run (q19.run i))) (q12 (q19.run i)) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) g
          (diag (q12 (q19.run i)))) q41 q39 :); have q44 := (fun (q43 : ShelfModel.Sample) => q0 _ _ (q20 q43) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q42 q44) :) :); (Transfer.dischargeProof _ _ _ h _ q18 q46 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q47 :) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q49 :); (Transfer.discharge _ _ _ _ _ q50 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q51 :)
        exact Transfer.doneClose _ _ q53); clear p a test_ready P f h; intro p f P h); exact h.2
  have eq : (a.proj Q).comp ((a.play f).comp (a.proj P)) = (a.play g).comp (a.proj P) := by
    rw [← a.corner (g:=Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Gates (delta% (delta% ρ.1).2)) × Scope (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Stock.Table (Stage.stock
      (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => onGate (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Gates
      (delta% (delta% ρ.1).2)) (fun ρ => Scope (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Gates (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope
      (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) Q) f) P) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                            let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                            let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                            have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                              (q6 : Rep q4.stage Q q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                              have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage f q12) =>
                              have q24 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage P q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                              (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                              Scope ρ.2) q8 _ Q _ (fun i => q5 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q11) q15) :); have q20 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ =>
                              Gates ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8 q7 Q) f (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩) (fun i => q12
                              (q15.run i)) q19 (Rep.reidx q13 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q8 _ P _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q18 :);
                              have q23 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ =>
                              onGate ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) (fun ρ => Scope ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2)
                              (fun ρ => Gates ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8 q7 Q) f) P) q14 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run i)))⟩, q5 (q11.run (q15.run i))⟩, q12
                              (q15.run i)⟩, q16 i⟩) q21 q22 :); (Transfer.doneBase q15.stage _ q23 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
                              (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :);
                              (Transfer.discharge _ _ _ _ _ q10 q27 :) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_readType _
                              (fun ρ => Scope ρ.2) _ _ q29 :); (Transfer.discharge _ _ _ _ _ q30 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q31 :)
                            exact Transfer.doneClose _ _ q33))) (by (suffices q0 : ∀ {x13 : Stage}, ∀ (x14 : Gates x13), ∀ (x15 : Scope x13), (Gate (Stage.stock x13) x14 ∧ ∃ g Q, Ready (Stage.e x13) (Stage.stock x13) x13.L⁻¹ g ∧ onGate Q x14 x15 = Stock.pre (Stage.stock x13) g (diag x15)) → ∀ (x17 : Scope x13), @And (Gate (Stage.stock x13) x14) (@Eq (Gates x13) (onGate x17 x14 x15) (onGate x17 x14 x15)) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                                                                        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                                                                        let q44 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q
                                                                        let q48 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) (fun ρ => Scope ρ.1.1.2) q14 (Transfer.Prog.push
                                                                          ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 f) P
                                                                        have q57 := fun (q25 : ShelfModel.Stage) => have q55 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Stage) (fixed Stage) _ p _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q28 :);
                                                                          have q54 := (fun (q30 : Reidx q25) (q31 : (i : ShelfModel.Sample) → Scope (q26 (q30.run i))) (q32 : Rep q30.stage Q q31) => have q33 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q27 q30) :);
                                                                          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q33 :); have q53 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → Gates (q26
                                                                          (q30.run (q35.run i)))) (q37 : Rep q35.stage f q36) => have q50 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → Scope (q26 (q30.run (q35.run
                                                                          (q38.run i))))) (q40 : Rep q38.stage P q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q30) q35) q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run (q35.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Scope ρ.2) q14 _ Q _ (fun i => q31 (q35.run (q38.run i))) q42 (Rep.reidx (Rep.reidx q32 q35) q38) :); have q45 := (@Transfer.Prog.models_push q38.stage
                                                                          ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 f (fun i => ⟨⟨PUnit.unit, q26 (q30.run (q35.run (q38.run i)))⟩, q31 (q35.run (q38.run i))⟩)
                                                                          (fun i => q36 (q38.run i)) q43 (Rep.reidx q37 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ q39 q45 q40 :);
                                                                          have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q42 :); have q49 := (@Transfer.Prog.fits q38.stage
                                                                          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ =>
                                                                          onGate ρ.1.1.2 ρ.1.2 ρ.2) q48 q8 (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q30.run (q35.run (q38.run i)))⟩, q31 (q35.run (q38.run i))⟩, q36 (q38.run i)⟩, q39 i⟩) q46 q47 :);
                                                                          (Transfer.doneBase q38.stage _ q49 :) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q26 (q30.run (q35.run i)))
                                                                          (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q27 q30) q35) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q51 :);
                                                                          (Transfer.discharge _ _ _ _ _ q52 q50 :) :); (Transfer.discharge _ _ _ _ _ q34 q53 :) :); (Transfer.discharge _ _ _ _ _ q29 q54 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q55 :)
                                                                        have q64 := Transfer.doneClose _ _ q57
                                                                        have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q77 := (fun (q4 : Reidx q1)
                                                                          (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                          (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q9 :);
                                                                          have q76 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage P q12) =>
                                                                          have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
                                                                          (Rep.reidx q3 q4) q11) :); have q16 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run
                                                                          (q11.run i))⟩) (fun i => q5 (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ P _ q12 q16 q13 :);
                                                                          have q18 := (@Transfer.Prog.tr_readProp q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gate
                                                                          (Stage.stock ρ.1.1.2) ρ.1.2 ∧ ∃ g Q, Ready (Stage.e ρ.1.1.2) (Stage.stock ρ.1.1.2) ρ.1.1.2.L⁻¹ g ∧ onGate Q ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.2) g (diag ρ.2))
                                                                          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                          Gates ρ.2) q8 q7 f) P) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q17 :); have q75 := (fun (q19 : Reidx q11.stage)
                                                                          (q20 : ∀ (i : ShelfModel.Sample), Gate (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) (q5 (q11.run (q19.run i))) ∧ ∃ g Q, Ready (Stage.e (q2 (q4.run (q11.run
                                                                          (q19.run i))))) (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) (q2 (q4.run (q11.run (q19.run i)))).L⁻¹ g ∧ onGate Q (q5 (q11.run (q19.run i))) (q12
                                                                          (q19.run i)) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q19.run i))))) g (diag (q12 (q19.run i)))) => have q72 := (fun (q21 : Reidx q19.stage)
                                                                          (q22 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q19.run (q21.run i)))))) (q23 : Rep q21.stage Q q22) => have q24 := (@Transfer.Prog.models_push q21.stage
                                                                          ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 f (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q21.run i))))⟩) (fun i => q5 (q11.run (q19.run
                                                                          (q21.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx
                                                                          (Rep.reidx q3 q4) q11) q19) q21)) (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _ (Rep.reidx q6 q11) q19) q21) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                          (Rep.reidx q3 q4) q11) q19) q21 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q19.run
                                                                          (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q14 _ Q _ q22 q59 q23 :);
                                                                          have q61 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q44 f (fun i => ⟨⟨PUnit.unit, q2 (q4.run
                                                                          (q11.run (q19.run (q21.run i))))⟩, q22 i⟩) (fun i => q5 (q11.run (q19.run (q21.run i)))) q60 (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f _
                                                                          (Rep.reidx q6 q11) q19) q21) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ (fun i => q12 (q19.run (q21.run i))) q61
                                                                          (@Rep.reidx _ q14 _ P _ (@Rep.reidx _ q14 _ P q12 q13 q19) q21) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q62 :);
                                                                          have q65 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                                                                          (fun ρ => Gates ρ.2) q8 q7 f) (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table
                                                                          (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate ρ.1.1.2 ρ.1.2 ρ.2) q48 q8 q64) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q21.run i))))⟩, q5 (q11.run (q19.run
                                                                          (q21.run i)))⟩) (fun i => onGate (q22 i) (q5 (q11.run (q19.run (q21.run i)))) (q12 (q19.run (q21.run i)))) q24 q63 :); have q66 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Scope ρ.1.1.2) q14 _ Q _ q22 q65 q23 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.1.2) q14 _ P _ (fun i => q12 (q19.run
                                                                          (q21.run i))) q66 (@Rep.reidx _ q14 _ P _ (@Rep.reidx _ q14 _ P q12 q13 q19) q21) :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate
                                                                          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ ρ.1.1.2 = onGate ρ.1.2 ρ.1.1.1.2 ρ.2) _ _ q67 :); have q70 := (fun (q69 : ShelfModel.Sample) => q0 _ _ (q20 (q21.run q69))
                                                                          (q22 q69) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q68 q70) :) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                          (fun i => q2 (q4.run (q11.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) :);
                                                                          have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q73 :); (Transfer.discharge _ _ _ _ _ q74 q72 :) :);
                                                                          (Transfer.dischargeProof _ _ _ h _ q18 q75 :) :); (Transfer.discharge _ _ _ _ _ q10 q76 :) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                          (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q78 :);
                                                                          (Transfer.discharge _ _ _ _ _ q79 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q80 :)
                                                                        exact Transfer.doneClose _ _ q82); clear p a test_ready P f h g Q e; intro p f P h Q); exact ⟨h.1,rfl⟩)]
    apply a.pre
    (suffices q0 : ∀ {x13 : Stage}, ∀ (x14 : Gates x13), ∀ (x15 : Scope x13), ∀ (x16 : Gates x13), ∀ (x17 : Scope x13), (Ready (Stage.e x13) (Stage.stock x13) x13.L⁻¹ x14 ∧ onGate x15 x16 x17 = Stock.pre (Stage.stock x13) x14
       (diag x17)) → @And (Gate (Stage.stock x13) x14) (@And (Scalar (Stage.stock x13) (diag x17)) (@Eq (Gates x13) (onGate x15 x16 x17) (Stock.pre (Stage.stock x13) x14 (diag x17)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
        let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
        let q36 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
        have q37 := @proj._proof_1 p P
        let q38 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => ChipScalar ρ.1.2) (fun ρ => diag ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 P) q36 q37
        let q59 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q14 q7 Q
        let q63 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) (fun ρ => Scope ρ.1.1.2) q14 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q59 f) P
        have q72 := fun (q40 : ShelfModel.Stage) => have q70 := (fun (q41 : ShelfModel.Sample → Stage) (q42 : Rep q40 p q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q41
          (@Transfer.Prog.models_empty q40) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q43 :); have q69 := (fun (q45 : Reidx q40) (q46 : (i : ShelfModel.Sample) → Scope (q41 (q45.run i)))
          (q47 : Rep q45.stage Q q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q41 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q42 q45) :);
          have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q48 :); have q68 := (fun (q50 : Reidx q45.stage) (q51 : (i : ShelfModel.Sample) → Gates (q41 (q45.run (q50.run i)))) (q52 : Rep q50.stage f q51) =>
          have q65 := (fun (q53 : Reidx q50.stage) (q54 : (i : ShelfModel.Sample) → Scope (q41 (q45.run (q50.run (q53.run i))))) (q55 : Rep q53.stage P q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q45) q50) q53 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q41 (q45.run (q50.run (q53.run i)))) (@Transfer.Prog.models_empty q53.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          Scope ρ.2) q14 _ Q _ (fun i => q46 (q50.run (q53.run i))) q57 (Rep.reidx (Rep.reidx q47 q50) q53) :); have q60 := (@Transfer.Prog.models_push q53.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q59 f
          (fun i => ⟨⟨PUnit.unit, q41 (q45.run (q50.run (q53.run i)))⟩, q46 (q50.run (q53.run i))⟩) (fun i => q51 (q53.run i)) q58 (Rep.reidx q52 q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Scope ρ.1.1.2) q14 _ P _ q54 q60 q55 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q57 :); have q64 := (@Transfer.Prog.fits q53.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate ρ.1.1.2 ρ.1.2 ρ.2) q63 q8 (fun i => ⟨⟨⟨⟨PUnit.unit, q41 (q45.run (q50.run
          (q53.run i)))⟩, q46 (q50.run (q53.run i))⟩, q51 (q53.run i)⟩, q54 i⟩) q61 q62 :); (Transfer.doneBase q53.stage _ q64 :) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q41 (q45.run
          (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q42 q45) q50) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q66 :); (Transfer.discharge _ _ _ _ _ q67 q65 :) :);
          (Transfer.discharge _ _ _ _ _ q49 q68 :) :); (Transfer.discharge _ _ _ _ _ q44 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type Stage) q70 :)
        have q77 := Transfer.doneClose _ _ q72
        have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q89 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i))) (q6 : Rep q4.stage g q5) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scope ρ.2) _ _ q9 :); have q88 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage Q q12) => have q85 := (fun (q15 : Reidx q11.stage)
          (q16 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q18 :); have q84 := (fun (q20 : Reidx q15.stage)
          (q21 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run (q20.run i)))))) (q22 : Rep q20.stage P q21) => have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g
          (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩) (fun i => q5 (q11.run (q15.run (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20)) (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q5 q6 q11) q15) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ Q _
          (fun i => q12 (q15.run (q20.run i))) q23 (@Rep.reidx _ q14 _ Q _ (@Rep.reidx _ q14 _ Q q12 q13 q15) q20) :); have q26 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2)
          (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 q25 Q) f (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run
          (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩) (fun i => q16 (q20.run i)) q24 (@Rep.reidx _ q8 _ f q16 q17 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.1.2) q14 _ P _ q21 q26 q22 :);
          have q28 := (@Transfer.Prog.tr_readProp q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) × Scope ρ.1.1.1.2) (fun ρ => Ready (Stage.e ρ.1.1.1.1.2)
          (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.1.2.L⁻¹ ρ.1.1.1.2 ∧ onGate ρ.1.1.2 ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 (diag ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Scope ρ.1.1.1.2) q14 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 q25 Q) f) P) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12 (q15.run
          (q20.run i))⟩, q16 (q20.run i)⟩, q21 i⟩) q27 :); have q83 := (fun (q29 : Reidx q20.stage) (q30 : ∀ (i : ShelfModel.Sample), Ready (Stage.e (q2 (q4.run (q11.run (q15.run (q20.run (q29.run i))))))) (Stage.stock (q2 (q4.run (q11.run
          (q15.run (q20.run (q29.run i))))))) (q2 (q4.run (q11.run (q15.run (q20.run (q29.run i)))))).L⁻¹ (q5 (q11.run (q15.run (q20.run (q29.run i))))) ∧ onGate (q12 (q15.run (q20.run (q29.run i)))) (q16 (q20.run (q29.run i))) (q21
          (q29.run i)) = Stock.pre (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q29.run i))))))) (q5 (q11.run (q15.run (q20.run (q29.run i))))) (diag (q21 (q29.run i)))) => have q31 := (Rep.reidx (@Rep.reidx _ q8 _ g _
          (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q5 q6 q11) q15) q20) q29 :); have q32 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run
          (q20.run (q29.run i)))))⟩) (fun i => q5 (q11.run (q15.run (q20.run (q29.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20) q29)) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run (q20.run (q29.run i))))))
          (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q14 _ P _ (fun i =>
          q21 (q29.run i)) q33 (Rep.reidx q22 q29) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@proj._proof_1 p P) _ q34 :); have q39 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
          ChipScalar ρ.1.2) q36 q25 q38 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q15.run (q20.run (q29.run i))))⟩) (fun i => diag (q21 (q29.run i))) q32 q35 :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q14 _ Q _ (fun i => q12 (q15.run (q20.run (q29.run i)))) q33 (@Rep.reidx _ q14 _ Q _ (@Rep.reidx _ q14 _ Q _ (@Rep.reidx _ q14 _ Q q12 q13 q15) q20) q29) :);
          have q74 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Gates ρ.1.2) q8 q59 f (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q29.run i)))))⟩, q12 (q15.run (q20.run
          (q29.run i)))⟩) (fun i => q16 (q20.run (q29.run i))) q73 (@Rep.reidx _ q8 _ f _ (@Rep.reidx _ q8 _ f q16 q17 q20) q29) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q14 _ P _ (fun i => q21 (q29.run i)) q74
          (Rep.reidx q22 q29) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q75 :); have q78 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2)
          (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q36 q25 q38) (Transfer.Prog.read
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate ρ.1.1.2 ρ.1.2 ρ.2) q63 q8 q77) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run
          (q15.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q15.run (q20.run (q29.run i))))⟩, diag (q21 (q29.run i))⟩) (fun i => onGate (q12 (q15.run (q20.run (q29.run i)))) (q16 (q20.run (q29.run i))) (q21 (q29.run i))) q39 q76 :);
          have q79 := (@Transfer.Prog.tr_readProp q29.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar
          (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q36 q25 q38) (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) × Gates ρ.1.2) × Scope ρ.1.1.2) (fun ρ => Stock.Table
          (Stage.stock ρ.1.1.1.2)) (fun ρ => onGate ρ.1.1.2 ρ.1.2 ρ.2) q63 q8 q77)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q29.run i)))))⟩, q5 (q11.run (q15.run (q20.run (q29.run i))))⟩, diag (q21
          (q29.run i))⟩, onGate (q12 (q15.run (q20.run (q29.run i)))) (q16 (q20.run (q29.run i))) (q21 (q29.run i))⟩) q78 :); have q81 := (fun (q80 : ShelfModel.Sample) => q0 _ _ _ _ (q30 q80) :); (Transfer.doneBase q29.stage _
          (Transfer.finish _ _ q79 q81) :) :); (Transfer.dischargeProof _ _ _ e _ q28 q83 :) :); (Transfer.discharge _ _ _ _ _ q19 q84 :) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run
          (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q86 :); (Transfer.discharge _ _ _ _ _ q87 q85 :) :);
          (Transfer.discharge _ _ _ _ _ q10 q88 :) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gates ρ.2) _ _ q90 :); (Transfer.discharge _ _ _ _ _ q91 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q92 :)
        exact Transfer.doneClose _ _ q94); clear p a test_ready P f h g Q e; intro p g Q f P e); exact ⟨e.1.gate,diag.scalar _,e.2⟩
  refine bot_unique (Sub.le_iff.mpr ?_)
  intro x hx
  rw [Sub.mem_inf,a.mem_view,Hom.mem_ker] at hx
  rw [← a.ready g (by (suffices q0 : ∀ {p : Stage} (g : Gates p) (Q : Scope p) (f : Gates p) (P : Scope p), Ready (Stage.e p) (Stage.stock p) p.L⁻¹ g ∧ onGate Q f P = Stock.pre (Stage.stock p) g (diag P) → Ready (Stage.e p)
                         (Stage.stock p) p.L⁻¹ g from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                          let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                          let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q42 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2 (q4.run i)))
                            (q6 : Rep q4.stage g q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q9 :); have q41 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage Q q12) =>
                            have q38 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Gates (q2 (q4.run (q11.run (q15.run i))))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                            (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Scope ρ.2) _ _ q18 :); have q37 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Scope (q2 (q4.run (q11.run (q15.run (q20.run i)))))) (q22 : Rep q20.stage P q21) =>
                            have q23 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩) (fun i => q5 (q11.run (q15.run
                            (q20.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20)) (@Rep.reidx _ q8 _ g _
                            (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g q5 q6 q11) q15) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q14 _ Q _ (fun i => q12 (q15.run (q20.run i))) q23 (@Rep.reidx _ q14 _ Q _
                            (@Rep.reidx _ q14 _ Q q12 q13 q15) q20) :); have q25 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gates ρ.1.1.2) q8 (Transfer.Prog.push
                            ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) Q) f (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run
                            (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩) (fun i => q16 (q20.run i)) q24 (@Rep.reidx _ q8 _ f q16 q17 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                            Scope ρ.1.1.1.2) q14 _ P _ q21 q25 q22 :); have q27 := (@Transfer.Prog.tr_readProp q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) × Scope ρ.1.1.1.2) (fun ρ =>
                            Ready (Stage.e ρ.1.1.1.1.2) (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.1.2.L⁻¹ ρ.1.1.1.2 ∧ onGate ρ.1.1.2 ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 (diag ρ.2)) (Transfer.Prog.push
                            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Scope ρ.1.1.1.2) q14 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ =>
                            Gates ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) Q) f) P) (fun i =>
                            ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run i))))⟩, q5 (q11.run (q15.run (q20.run i)))⟩, q12 (q15.run (q20.run i))⟩, q16 (q20.run i)⟩, q21 i⟩) q26 :); have q36 := (fun (q28 : Reidx q20.stage)
                            (q29 : ∀ (i : ShelfModel.Sample), Ready (Stage.e (q2 (q4.run (q11.run (q15.run (q20.run (q28.run i))))))) (Stage.stock (q2 (q4.run (q11.run (q15.run (q20.run (q28.run i))))))) (q2 (q4.run (q11.run (q15.run
                            (q20.run (q28.run i)))))).L⁻¹ (q5 (q11.run (q15.run (q20.run (q28.run i))))) ∧ onGate (q12 (q15.run (q20.run (q28.run i)))) (q16 (q20.run (q28.run i))) (q21 (q28.run i)) = Stock.pre (Stage.stock (q2 (q4.run
                            (q11.run (q15.run (q20.run (q28.run i))))))) (q5 (q11.run (q15.run (q20.run (q28.run i))))) (diag (q21 (q28.run i)))) => have q30 := (Rep.reidx (@Rep.reidx _ q8 _ g _ (@Rep.reidx _ q8 _ g _
                            (@Rep.reidx _ q8 _ g q5 q6 q11) q15) q20) q28 :); have q31 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q15.run
                            (q20.run (q28.run i)))))⟩) (fun i => q5 (q11.run (q15.run (q20.run (q28.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
                            (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q15) q20) q28)) q30 :); have q32 := (@Transfer.Prog.tr_readProp q28.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Ready (Stage.e ρ.1.2)
                            (Stage.stock ρ.1.2) ρ.1.2.L⁻¹ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8 q7 g) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q15.run (q20.run (q28.run i)))))⟩, q5 (q11.run (q15.run
                            (q20.run (q28.run i))))⟩) q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ _ _ _ (q29 q33) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q32 q34) :) :);
                            (Transfer.dischargeProof _ _ _ e _ q27 q36 :) :); (Transfer.discharge _ _ _ _ _ q19 q37 :) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
                            (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q39 :); (Transfer.discharge _ _ _ _ _ q40 q38 :) :);
                            (Transfer.discharge _ _ _ _ _ q10 q41 :) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (Transfer.Prog.rep_readType _
                            (fun ρ => Gates ρ.2) _ _ q43 :); (Transfer.discharge _ _ _ _ _ q44 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q45 :)
                          exact Transfer.doneClose _ _ q47); clear p a test_ready P f h g Q e eq hx; intro p g Q f P e); exact e.1),Hom.mem_ker]
  simpa [hx.1,hx.2] using Hom.congr eq.symm x

end Console
end OAI.NumberTheory.EllipticRank.Geo
