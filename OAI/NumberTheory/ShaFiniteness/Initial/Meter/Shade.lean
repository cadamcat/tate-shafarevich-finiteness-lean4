-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Send
public import OAI.NumberTheory.EllipticRank.Oscillator.Laminate
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

/-!
# Mask algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Setup

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Classical IPred
set_option synthInstance.maxSize 4096

variable (u : Setup)

def shade (p : IPred u.h.I) : u.params.mat :=
  u.params.k.panelMask (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) → Prop) (fun ρ i => (delta% ρ.2) (delta% i.1))
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred u.h.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) p) (IPred (params u).L) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                              have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) =>
                              have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                              have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q22 := (fun
                              (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage u.d.S q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q10 q12 q11 :);
                              have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred u.h.I) _ p _ q8 q13 q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q10 q15 q11 :);
                              have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((params u).L) _ (fun i => q2
                              (q7.run i) × q10 i) (@Transfer.Prog.models_empty q7.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18
                              (@Transfer.tr_std q7.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q7.stage
                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop)
                              (IPred u.h.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) p)
                              (IPred (params u).L) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q10 i⟩, q8 i⟩) q14 q20 :); (Transfer.doneBase q7.stage _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
                              (Type 1) Type) q22 :) :); (Transfer.discharge _ _ (IPred u.h.I) _ _ q6 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
                            exact Transfer.doneClose _ _ q27)))

def pane (i : u.h.I) : u.params.mat :=
  u.shade (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ j => j = (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2)) u.h.I
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) i) (IPred u.h.I) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q13 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
                 have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _
                 (fun ρ => ρ.2) u.h.I _ i _ q5 q10 q6 :); have q12 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                 ρ.2) u.h.I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) i) (IPred u.h.I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q11 q9 :);
                 (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.discharge _ _ _ _ _ q3 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
               exact Transfer.doneClose _ _ q16)))

theorem shade_full : u.shade fullP = 1 := by
  (suffices q0 : ∀ (capture : Type), ∀ (x3 : Type), @Eq (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Matrix.diagonal (capture × x3) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (i : capture × x3) => @ite
     ((field u.d).K) ((fun i => (fun x => True) i.1) i) (propDecidable ((fun i => (fun x => True) i.1) i)) (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))
     (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@OfNat.ofNat (Matrix (capture × x3) (capture × x3) (field u.d).K) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × x3) (capture × x3) (field u.d).K)
     (@Matrix.one (capture × x3) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := (params u).k
      let q8 := (params u).L
      let q9 := IPred u.h.I
      let q10 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty u.h.I) u.d.S) fullP
      let q11 := IPred q8
      have q38 := fun (q12 : ShelfModel.Stage) => have q36 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 u.h.I q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q15 (@Transfer.tr_std q12 Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q16 :); have q35 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → Prop) (q20 : Rep q18.stage (I := q9) (α := fun (i : ShelfModel.Sample) => q13 (q18.run i) → Prop) fullP q19) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
        (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q33 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q18.stage u.d.S q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q9 _ fullP _ q19 q24 q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q21 q26 q22 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q13 (q18.run i) × q21 i) (@Transfer.Prog.models_empty q18.stage) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q18.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
        have q32 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q10 q11 (fun i => ⟨⟨⟨PUnit.unit, q13
        (q18.run i)⟩, q21 i⟩, q19 i⟩) q25 q31 :); (Transfer.doneBase q18.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage (Type 1) Type) q33 :) :); (Transfer.discharge _ _ q9 _ _ q17 q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q36 :)
      have q39 := Transfer.doneClose _ _ q38
      let q40 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q10 q11 q39
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 u.h.I) _ q41 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q56 := (fun
        (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q41 q6 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _
        (fun i => field u.d) q44 (@Transfer.tr_std q1 StationField (field u.d)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q47 q6 :); have q49 := (@Transfer.Prog.models_push q1
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) fullP (fun i =>
        ⟨⟨PUnit.unit, q2 i⟩, q5 i⟩) (fun i x => True) q48 q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q11 _ q40 _ (fun i i_1 => True) q45 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q49) :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q7 q8 q40) _ q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q7 q8) _ q45 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0
        (q2 q53) (q5 q53) :); have q55 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (shade u fullP) _ _ _ q51 q52) q54 :); (Transfer.doneBase q1 _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q58 :)
      exact Transfer.doneClose _ _ q60); intro capture capture); ext; simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem shade_empty : u.shade emptyP = 0 := by
  (suffices q0 : ∀ (capture : Type), ∀ (x3 : Type), @Eq (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Matrix.diagonal (capture × x3) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (i : capture × x3) => @ite
     ((field u.d).K) ((fun i => (fun x => False) i.1) i) (propDecidable ((fun i => (fun x => False) i.1) i)) (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@OfNat.ofNat (Matrix (capture × x3) (capture × x3) (field u.d).K)
     (nat_lit 0) (@Zero.toOfNat0 (Matrix (capture × x3) (capture × x3) (field u.d).K) (@Matrix.zero (capture × x3) (capture × x3) ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := (params u).k
      let q8 := (params u).L
      let q9 := IPred u.h.I
      let q10 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty u.h.I) u.d.S) emptyP
      let q11 := IPred q8
      have q38 := fun (q12 : ShelfModel.Stage) => have q36 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 u.h.I q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q15 (@Transfer.tr_std q12 Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q16 :); have q35 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → Prop) (q20 : Rep q18.stage (I := q9) (α := fun (i : ShelfModel.Sample) => q13 (q18.run i) → Prop) emptyP q19) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
        (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q33 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q18.stage u.d.S q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q9 _ emptyP _ q19 q24 q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q21 q26 q22 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q13 (q18.run i) × q21 i) (@Transfer.Prog.models_empty q18.stage) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q18.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
        have q32 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q10 q11 (fun i => ⟨⟨⟨PUnit.unit, q13
        (q18.run i)⟩, q21 i⟩, q19 i⟩) q25 q31 :); (Transfer.doneBase q18.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage (Type 1) Type) q33 :) :); (Transfer.discharge _ _ q9 _ _ q17 q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q36 :)
      have q39 := Transfer.doneClose _ _ q38
      let q40 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q10 q11 q39
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 u.h.I) _ q41 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q57 := (fun
        (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q41 q6 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _
        (fun i => field u.d) q44 (@Transfer.tr_std q1 StationField (field u.d)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q47 q6 :); have q49 := (@Transfer.Prog.models_push q1
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) emptyP (fun i =>
        ⟨⟨PUnit.unit, q2 i⟩, q5 i⟩) (fun i x => False) q48 q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q11 _ q40 _ (fun i i_1 => False) q45 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q49) :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q7 q8 q40) _ q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q7 q8 q8) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ _
        (@Transfer.Prog.models_push q1 _ _ q4 _ q8 _ _ q44 q43) (@Transfer.tr_std q1 StationField (field u.d))) :); have q53 := (Transfer.tr_eq _ _ (shade u emptyP) _ _ _ q51 q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 (q2 q54)
        (q5 q54) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
      exact Transfer.doneClose _ _ q61); intro capture capture); ext; simp [Matrix.diagonal_apply]

theorem shade_plus {p : IPred u.h.I} {i : u.h.I} (hi : i ∉ p) :
    u.shade (plus i p) = u.pane i + u.shade p := by
  (suffices q0 : ∀ (capture : Type), ∀ {x6 : capture → Prop}, ∀ {x7 : capture}, (¬x6 x7) → ∀ (x9 : Type), @Eq (Matrix (capture × x9) (capture × x9) (field u.d).K) (@Matrix.diagonal (capture × x9) ((field u.d).K) (fun a b => propDecidable
     (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (fun (x10 : capture × x9) => @ite ((field u.d).K) ((fun i => (fun j => j = x7 ∨ x6 j) i.1) x10) (propDecidable ((fun i => (fun j => j = x7 ∨ x6 j) i.1) x10)) (@OfNat.ofNat ((field u.d).K) (nat_lit 1)
     (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@HAdd.hAdd (Matrix (capture × x9) (capture × x9)
     (field u.d).K) (Matrix (capture × x9) (capture × x9) (field u.d).K) (Matrix (capture × x9) (capture × x9) (field u.d).K) (@instHAdd (Matrix (capture × x9) (capture × x9) (field u.d).K) (@Matrix.add (capture × x9) (capture × x9)
     ((field u.d).K) (@Distrib.toAdd ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))))) (@Matrix.diagonal (capture × x9) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x10 : capture × x9) => @ite ((field u.d).K) ((fun i => (fun j => j = x7) i.1) x10) _ (@OfNat.ofNat
     ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@Matrix.diagonal (capture × x9)
     ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x10 : capture × x9) => @ite ((field u.d).K) ((fun i => x6 i.1) x10) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      let q12 := IPred q5
      let q27 := (params u).k
      let q28 := (params u).L
      let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5
      let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q29 u.d.S
      let q31 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q12 q30 (plus i p)
      let q32 := IPred q28
      have q59 := fun (q33 : ShelfModel.Stage) => have q57 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q33 q5 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q34 (@Transfer.Prog.models_empty q33) q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q36 (@Transfer.tr_std q33 Type Prop) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q56 := (fun
        (q39 : Reidx q33) (q40 : (i : ShelfModel.Sample) → q34 (q39.run i) → Prop) (q41 : Rep q39.stage (plus i p) q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q34 (q39.run i))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q35 q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q34 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q35 q39) :);
        have q54 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q39.stage u.d.S q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q42 q44 q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Prop) q12 _ (plus i p) _ q40 q45 q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q42 q47 q43 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q34 (q39.run i) × q42 i) (@Transfer.Prog.models_empty q39.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _
        (fun i => Prop) q50 (@Transfer.tr_std q39.stage Type Prop) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q39.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q31 q32 (fun i => ⟨⟨⟨PUnit.unit, q34 (q39.run i)⟩, q42 i⟩, q40 i⟩) q46 q52 :);
        (Transfer.doneBase q39.stage _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage (Type 1) Type) q54 :) :); (Transfer.discharge _ _ q12 _ _ q38 q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 1) Type) q57 :)
      have q60 := Transfer.doneClose _ _ q59
      let q61 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q31 q32 q60
      have q74 := NF.instAddElMat._proof_1 q27 q28 q28 (pane u i) (shade u p)
      let q75 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q5 q29 i
      have q91 := fun (q76 : ShelfModel.Stage) => have q89 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 q5 q77) => have q88 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → q77 (q79.run i))
        (q81 : Rep q79.stage i q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) q5 _ i _ q80 q82 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q84 (@Transfer.tr_std q79.stage Type Prop) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :);
        have q87 := (@Transfer.Prog.fits q79.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q75 q12 (fun i => ⟨⟨PUnit.unit, q77 (q79.run i)⟩, q80 i⟩) q83 q86 :);
        (Transfer.doneBase q79.stage _ q87 :) :); (Transfer.discharge _ _ _ _ _ q78 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q89 :)
      have q92 := Transfer.doneClose _ _ q91
      let q93 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q75 q12 q92
      let q94 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q12 q30 q93
      have q121 := fun (q95 : ShelfModel.Stage) => have q119 := (fun (q96 : ShelfModel.Sample → Type) (q97 : Rep q95 q5 q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q96 (@Transfer.Prog.models_empty q95) q97 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q98 (@Transfer.tr_std q95 Type Prop) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q118 := (fun
        (q101 : Reidx q95) (q102 : (i : ShelfModel.Sample) → q96 (q101.run i) → Prop) (q103 : Rep q101.stage q93 q102) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q96 (q101.run i))
        (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q97 q101) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q96 (q101.run i)) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q97 q101) :);
        have q116 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q101.stage u.d.S q104) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q104 q106 q105 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Prop) q12 _ q93 _ q102 q107 q103 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q104 q109 q105 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q96 (q101.run i) × q104 i) (@Transfer.Prog.models_empty q101.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed Prop) _ (fun i => Prop) q112 (@Transfer.tr_std q101.stage Type Prop) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :); have q115 := (@Transfer.Prog.fits q101.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q94 q32 (fun i => ⟨⟨⟨PUnit.unit, q96 (q101.run i)⟩, q104 i⟩, q102 i⟩) q108 q114 :);
        (Transfer.doneBase q101.stage _ q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101.stage (Type 1) Type) q116 :) :); (Transfer.discharge _ _ q12 _ _ q100 q118 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) Type) q119 :)
      have q122 := Transfer.doneClose _ _ q121
      let q123 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q94 q32 q122
      let q127 := NF.mat q27 q28 q28
      let q131 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q12 q30 p
      have q158 := fun (q132 : ShelfModel.Stage) => have q156 := (fun (q133 : ShelfModel.Sample → Type) (q134 : Rep q132 q5 q133) => have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q133
        (@Transfer.Prog.models_empty q132) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q135 (@Transfer.tr_std q132 Type Prop) :); have q137 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q136 :); have q155 := (fun (q138 : Reidx q132) (q139 : (i : ShelfModel.Sample) → q133 (q138.run i) → Prop) (q140 : Rep q138.stage p q139) => have q143 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q133 (q138.run i)) (@Transfer.Prog.models_empty q138.stage) (Rep.reidx q134 q138) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q133 (q138.run i))
        (@Transfer.Prog.models_empty q138.stage) (Rep.reidx q134 q138) :); have q153 := (fun (q141 : ShelfModel.Sample → Type) (q142 : Rep q138.stage u.d.S q141) => have q144 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q141 q143 q142 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q12 _ p _ q139 q144 q140 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q141 q146 q142 :);
        have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q133 (q138.run i) × q141 i)
        (@Transfer.Prog.models_empty q138.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q149 (@Transfer.tr_std q138.stage Type Prop) :);
        have q151 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q150 :); have q152 := (@Transfer.Prog.fits q138.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i =>
        ρ.2 i.1) q131 q32 (fun i => ⟨⟨⟨PUnit.unit, q133 (q138.run i)⟩, q141 i⟩, q139 i⟩) q145 q151 :); (Transfer.doneBase q138.stage _ q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q138.stage (Type 1) Type) q153 :) :);
        (Transfer.discharge _ _ q12 _ _ q137 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132 (Type 1) Type) q156 :)
      have q159 := Transfer.doneClose _ _ q158
      let q160 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q131 q32 q159
      have q177 := fun (q1 : ShelfModel.Stage) => have q175 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q174 := (fun
        (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q172 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage i q14) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q5 (fixed Prop)) _ p _ (fun i => q10 (q13.run i)) q17
        (Rep.reidx q11 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ i _ q14 q18 q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed Prop) p i) _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p i) _ (fun i => q10 (q13.run i) (q14 i)) (@Transfer.Prog.models_empty q13.stage) q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2) _ _ q21 :); have q170 := (fun (q23 : Reidx q13.stage) (q24 : ∀ (i : ShelfModel.Sample), ¬q10 (q13.run (q23.run i)) (q14 (q23.run i))) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run
        (q13.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q23) :); have q66 := (@Transfer.tr_std q23.stage StationField (field u.d) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (@plus._proof_1 q5 i p) _ (@Transfer.Prog.models_push _ _ _ q12 _ p _ _ (@Transfer.Prog.models_push _ _ _ q5 _ i _ _ q62 (@Rep.reidx _ q5 _ i q14 q15 q23)) (@Rep.reidx _ q12 _ p _ (Rep.reidx q11 q13) q23)) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q9.run (q13.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q23) :); have q168 := (fun
        (q25 : ShelfModel.Sample → Type) (q26 : Rep q23.stage u.d.S q25) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q25 q62 q26 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q2 (q9.run (q13.run (q23.run i))) × q25 i) (@Transfer.Prog.models_empty q23.stage) q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q27 _ (fun i => field u.d) q65 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q25 q69 q26 :); have q71 := (@Transfer.Prog.models_push q23.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q12 q30 (plus i p) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q13.run (q23.run i)))⟩, q25 i⟩) (fun i j => j = q14 (q23.run i) ∨ q10 (q13.run (q23.run i)) j) q70 q68 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q32 _ q61 _ (fun i i_1 => i_1.1 = q14 (q23.run i) ∨ q10 (q13.run (q23.run i)) i_1.1) q67 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q71) :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q27 q28 q61) _ q72 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q12 _ q93 _ (fun i j => j = q14 (q23.run i)) q70
        (@Transfer.Prog.rep_read _ _ _ _ q75 q12 q92 _ (@Transfer.Prog.models_push _ _ _ q5 q29 i _ _ q69 (@Rep.reidx _ q5 _ i q14 q15 q23))) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q32 _ q123 _ (fun i i_1 =>
        i_1.1 = q14 (q23.run i)) q67 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q124) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q27 q28 q123) _ q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q28 _ (fun i => q2 (q9.run (q13.run (q23.run i))) × q25 i) q65 q64 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q27 _ (fun i => field u.d) q128 q66 :);
        have q130 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q127 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q28) q28) q27) (pane u i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run
        (q13.run (q23.run i))) × q25 i⟩, q2 (q9.run (q13.run (q23.run i))) × q25 i⟩, field u.d⟩) (fun (x66 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q9.run (q13.run (q23.run x66))) × q25 x66) ((field u.d).K) (fun a b => propDecidable
        (a = b)) _ (fun i => if i.1 = q14 (q23.run x66) then 1 else 0)) q129 q126 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q32 _ q160 _ (fun i i_1 => q10 (q13.run (q23.run i)) i_1.1) q67
        (@Transfer.Prog.rep_read _ _ _ _ q131 q32 q159 _ (@Transfer.Prog.models_push _ _ _ q12 q30 p _ _ q70 (@Rep.reidx _ q12 _ p _ (Rep.reidx q11 q13) q23))) :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.panelMask._proof_1 q27 q28 q160) _ q161 :); have q163 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q127 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q127 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q28) q28) q27) (pane u i)) (shade u p) (fun
        (x75 : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (⟨⟨⟨PUnit.unit, q2 (q9.run (q13.run (q23.run x75))) × q25 x75⟩, q2 (q9.run (q13.run
        (q23.run x75))) × q25 x75⟩, field u.d⟩) (@Matrix.diagonal (q2 (q9.run (q13.run (q23.run x75))) × q25 x75) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q14 (q23.run x75) then 1 else 0))) (fun
        (x75 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q9.run (q13.run (q23.run x75))) × q25 x75) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if q10 (q13.run (q23.run x75)) i.1 then 1 else 0)) q130 q162 :);
        have q164 := (Transfer.tr_eq _ _ (shade u (plus i p)) _ _ _ q73 (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q163) :); have q166 := (fun (q165 : ShelfModel.Sample) => q0 _ (q24 q165) (q25 q165) :); (Transfer.doneBase q23.stage _
        (Transfer.finish _ _ q164 q166) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage (Type 1) Type) q168 :) :); (Transfer.dischargeProof _ _ _ hi _ (Transfer.tr_not (i ∈ p) _ q22) q170 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q172 :) :); (Transfer.discharge _ _ q12 _ _ q8 q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q175 :)
      exact Transfer.doneClose _ _ q177); clear p i hi; intro capture p i hi capture)
  ext ⟨j,a⟩ b
  by_cases e : j = i <;> simp [Matrix.diagonal_apply,e,hi]

theorem pane_square (i : u.h.I) : u.pane i * u.pane i = u.pane i := by
  (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), ∀ (x5 : Finite (capture × x4)), ∀ (x6 : capture), @Eq (Matrix (capture × x4) (capture × x4) (field u.d).K) (@HMul.hMul (Matrix (capture × x4) (capture × x4) (field u.d).K) (Matrix
     (capture × x4) (capture × x4) (field u.d).K) (Matrix (capture × x4) (capture × x4) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x4) (capture × x4) (capture × x4) ((field u.d).K) (@Fintype.ofFinite
     (capture × x4) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
     Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
     (⟨⟨⟨⟨⟨PUnit.unit, capture × x4⟩, capture × x4⟩, field u.d⟩, capture × x4⟩, x5⟩) (@Matrix.diagonal (capture × x4) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x7 : capture × x4) => @ite ((field u.d).K) ((fun i =>
     (fun j => j = x6) i.1) x7) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0
     ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field))))))))))) (@Matrix.diagonal (capture × x4) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x7 : capture × x4) => @ite ((field u.d).K) ((fun i => (fun j => j = x6) i.1) x7) _ (@OfNat.ofNat
     ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))))) (@Distrib.toMul
     ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Matrix.diagonal (capture × x4)
     ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x7 : capture × x4) => @ite ((field u.d).K) ((fun i => (fun j => j = x6) i.1) x7) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@Matrix.diagonal (capture × x4) ((field u.d).K) (fun a b => propDecidable
     (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (fun (x7 : capture × x4) => @ite ((field u.d).K) ((fun i => (fun j => j = x6) i.1) x7) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) (@Matrix.diagonal (capture × x4) ((field u.d).K) (fun a b => propDecidable
     (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (fun (x7 : capture × x4) => @ite ((field u.d).K) ((fun i => (fun j => j = x6) i.1) x7) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q7 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx u.d.S u.d.idx)
      let q8 := (params u).L
      let q19 := (params u).k
      have q20 := @NF.instHMulElMatOfHFinite._proof_2 q19 q8 _ q8 q7 (pane u i) (pane u i)
      let q32 := IPred u.h.I
      let q33 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I
      let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I q33 i
      have q50 := fun (q35 : ShelfModel.Stage) => have q48 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q35 u.h.I q36) => have q47 := (fun (q38 : Reidx q35) (q39 : (i : ShelfModel.Sample) → q36 (q38.run i))
        (q40 : Rep q38.stage i q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) u.h.I _ i _ q39 q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q43 (@Transfer.tr_std q38.stage Type Prop) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :);
        have q46 := (@Transfer.Prog.fits q38.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q34 q32 (fun i => ⟨⟨PUnit.unit, q36 (q38.run i)⟩, q39 i⟩) q42 q45 :);
        (Transfer.doneBase q38.stage _ q46 :) :); (Transfer.discharge _ _ _ _ _ q37 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q48 :)
      have q51 := Transfer.doneClose _ _ q50
      let q52 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q34 q32 q51
      let q53 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q33 u.d.S) q52
      let q54 := IPred q8
      have q81 := fun (q55 : ShelfModel.Stage) => have q79 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q55 u.h.I q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q56
        (@Transfer.Prog.models_empty q55) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q58 (@Transfer.tr_std q55 Type Prop) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q59 :); have q78 := (fun (q61 : Reidx q55) (q62 : (i : ShelfModel.Sample) → q56 (q61.run i) → Prop) (q63 : Rep q61.stage q52 q62) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i =>
        q56 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q57 q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q56 (q61.run i)) (@Transfer.Prog.models_empty q61.stage)
        (Rep.reidx q57 q61) :); have q76 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q61.stage u.d.S q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q64 q66 q65 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q32 _ q52 _ q62 q67 q63 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q64 q69 q65 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q56 (q61.run i) × q64 i) (@Transfer.Prog.models_empty q61.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed Prop) _ (fun i => Prop) q72 (@Transfer.tr_std q61.stage Type Prop) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (@Transfer.Prog.fits q61.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q53 q54 (fun i => ⟨⟨⟨PUnit.unit, q56 (q61.run i)⟩, q64 i⟩, q62 i⟩) q68 q74 :);
        (Transfer.doneBase q61.stage _ q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage (Type 1) Type) q76 :) :); (Transfer.discharge _ _ q32 _ _ q60 q78 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q79 :)
      have q82 := Transfer.doneClose _ _ q81
      let q83 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q53 q54 q82
      let q91 := NF.mat q19 q8 q8
      have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q102 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q12 :);
        have q100 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q14.run i) × q5 (q14.run i))) => have q98 := (fun (q16 : Reidx q14.stage) (q17 : (i : ShelfModel.Sample) → q2 (q14.run (q16.run i)))
        (q18 : Rep q16.stage i q17) => have q22 := (fun (q21 : ShelfModel.Sample) => q15 (q16.run q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q14) q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run (q16.run i))) q23 (Rep.reidx (Rep.reidx q6 q14) q16) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i))) q26 q25 :);
        have q28 := (@Transfer.tr_std q16.stage StationField (field u.d) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q19 _ (fun i => field u.d) q27 q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i))) q29 q25 :); have q31 := (@Transfer.Prog.models_assumeProof q16.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q8) q8) q19) q8) q7 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i))⟩, q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i))⟩, field u.d⟩, q2 (q14.run (q16.run i)) × q5
        (q14.run (q16.run i))⟩) q22 q30 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q14) q16) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run (q16.run i))) q84 (Rep.reidx (Rep.reidx q6 q14) q16) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ q51 _
        (@Transfer.Prog.models_push _ _ _ _ q33 i _ q17 q84 q18) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q32 _ q52 _ (fun i j => j = q17 i) q85 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q19 _ (fun i => field u.d) q26 q28 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q54 _ q83 _ (fun i i_1 => i_1.1 = q17 i) q88
        (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q87) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q19 q8 q83) _ q89 :); have q92 := (@Transfer.Prog.models_push q16.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q91 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q8) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q8) q8) q19) q8) q7) (pane u i) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i))⟩, q2 (q14.run (q16.run i)) × q5 (q14.run (q16.run i))⟩, field u.d⟩, q2 (q14.run
        (q16.run i)) × q5 (q14.run (q16.run i))⟩, q15 (q16.run i)⟩) (fun (x53 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q14.run (q16.run x53)) × q5 (q14.run (q16.run x53))) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i =>
        if i.1 = q17 x53 then 1 else 0)) q31 q90 :); have q93 := (@Transfer.Prog.models_push q16.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q91
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q91 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q8) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q8) q8) q19) q8) q7) (pane u i)) (pane u i) (fun (x54 : ShelfModel.Sample) => @Sigma.mk
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q16.run x54)) × q5 (q14.run (q16.run x54))⟩, q2
        (q14.run (q16.run x54)) × q5 (q14.run (q16.run x54))⟩, field u.d⟩, q2 (q14.run (q16.run x54)) × q5 (q14.run (q16.run x54))⟩, q15 (q16.run x54)⟩) (@Matrix.diagonal (q2 (q14.run (q16.run x54)) × q5 (q14.run (q16.run x54)))
        ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q17 x54 then 1 else 0))) (fun (x53 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q14.run (q16.run x53)) × q5 (q14.run (q16.run x53))) ((field u.d).K)
        (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q17 x53 then 1 else 0)) q92 q90 :); have q94 := (Transfer.tr_eq _ _ _ (pane u i) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q93) q90 :); have q96 := (fun
        (q95 : ShelfModel.Sample) => q0 _ _ (q15 (q16.run q95)) (q17 q95) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q94 q96) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q14) q98 :) :); (Transfer.dischargeProof _ _ _
        (id q7) _ (Transfer.tr_fact (IsHFinite q8) _ q13) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q104 :)
      exact Transfer.doneClose _ _ q106); clear i; intro capture capture capture i)
  ext a b
  simp [Matrix.diagonal_apply]
  grind

theorem pane_disj {i j : u.h.I} (h : i ≠ j) : u.pane i * u.pane j = 0 := by
  (suffices q0 : ∀ (capture : Type), ∀ {x6 : capture}, ∀ {x7 : capture}, (¬x6 = x7) → ∀ (x9 : Type), ∀ (x10 : Finite (capture × x9)), @Eq (Matrix (capture × x9) (capture × x9) (field u.d).K) (@HMul.hMul (Matrix (capture × x9) (capture × x9)
     (field u.d).K) (Matrix (capture × x9) (capture × x9) (field u.d).K) (Matrix (capture × x9) (capture × x9) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x9) (capture × x9) (capture × x9) ((field u.d).K)
     (@Fintype.ofFinite (capture × x9) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
     (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
     (⟨⟨⟨⟨⟨PUnit.unit, capture × x9⟩, capture × x9⟩, field u.d⟩, capture × x9⟩, x10⟩) (@Matrix.diagonal (capture × x9) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x11 : capture × x9) => @ite ((field u.d).K) ((fun i =>
     (fun j => j = x6) i.1) x11) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0
     ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field))))))))))) (@Matrix.diagonal (capture × x9) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x11 : capture × x9) => @ite ((field u.d).K) ((fun i => (fun j => j = x7) i.1) x11) _ (@OfNat.ofNat
     ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))))) (@Distrib.toMul
     ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Matrix.diagonal (capture × x9)
     ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x11 : capture × x9) => @ite ((field u.d).K) ((fun i => (fun j => j = x6) i.1) x11) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@Matrix.diagonal (capture × x9) ((field u.d).K) (fun a b => propDecidable
     (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (fun (x11 : capture × x9) => @ite ((field u.d).K) ((fun i => (fun j => j = x7) i.1) x11) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) (@OfNat.ofNat (Matrix (capture × x9) (capture × x9) (field u.d).K)
     (nat_lit 0) (@Zero.toOfNat0 (Matrix (capture × x9) (capture × x9) (field u.d).K) (@Matrix.zero (capture × x9) (capture × x9) ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q16 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx u.d.S u.d.idx)
      let q20 := (params u).L
      let q25 := (params u).k
      have q26 := @NF.instHMulElMatOfHFinite._proof_2 q25 q20 _ q20 q16 (pane u i) (pane u j)
      let q37 := IPred u.h.I
      let q38 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I
      let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q38 u.d.S
      let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I q38 i
      have q56 := fun (q41 : ShelfModel.Stage) => have q54 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q41 u.h.I q42) => have q53 := (fun (q44 : Reidx q41) (q45 : (i : ShelfModel.Sample) → q42 (q44.run i))
        (q46 : Rep q44.stage i q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q42 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q43 q44) :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) u.h.I _ i _ q45 q47 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q42 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q43 q44) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q49 (@Transfer.tr_std q44.stage Type Prop) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
        have q52 := (@Transfer.Prog.fits q44.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q40 q37 (fun i => ⟨⟨PUnit.unit, q42 (q44.run i)⟩, q45 i⟩) q48 q51 :);
        (Transfer.doneBase q44.stage _ q52 :) :); (Transfer.discharge _ _ _ _ _ q43 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 1) Type) q54 :)
      have q57 := Transfer.doneClose _ _ q56
      let q58 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q40 q37 q57
      let q59 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q37 q39 q58
      let q60 := IPred q20
      have q87 := fun (q61 : ShelfModel.Stage) => have q85 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q61 u.h.I q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q62
        (@Transfer.Prog.models_empty q61) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q64 (@Transfer.tr_std q61 Type Prop) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q65 :); have q84 := (fun (q67 : Reidx q61) (q68 : (i : ShelfModel.Sample) → q62 (q67.run i) → Prop) (q69 : Rep q67.stage q58 q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i =>
        q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage)
        (Rep.reidx q63 q67) :); have q82 := (fun (q70 : ShelfModel.Sample → Type) (q71 : Rep q67.stage u.d.S q70) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q70 q72 q71 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q37 _ q58 _ q68 q73 q69 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q70 q75 q71 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q62 (q67.run i) × q70 i) (@Transfer.Prog.models_empty q67.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed Prop) _ (fun i => Prop) q78 (@Transfer.tr_std q67.stage Type Prop) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q67.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q59 q60 (fun i => ⟨⟨⟨PUnit.unit, q62 (q67.run i)⟩, q70 i⟩, q68 i⟩) q74 q80 :);
        (Transfer.doneBase q67.stage _ q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage (Type 1) Type) q82 :) :); (Transfer.discharge _ _ q37 _ _ q66 q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q85 :)
      have q88 := Transfer.doneClose _ _ q87
      let q89 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q59 q60 q88
      let q97 := NF.mat q25 q20 q20
      let q99 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I q38 j
      have q115 := fun (q100 : ShelfModel.Stage) => have q113 := (fun (q101 : ShelfModel.Sample → Type) (q102 : Rep q100 u.h.I q101) => have q112 := (fun (q103 : Reidx q100) (q104 : (i : ShelfModel.Sample) → q101 (q103.run i))
        (q105 : Rep q103.stage j q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q101 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q102 q103) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) u.h.I _ j _ q104 q106 q105 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q101 (q103.run i)) (@Transfer.Prog.models_empty q103.stage)
        (Rep.reidx q102 q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q108 (@Transfer.tr_std q103.stage Type Prop) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (@Transfer.Prog.fits q103.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q99 q37 (fun i => ⟨⟨PUnit.unit, q101 (q103.run i)⟩, q104 i⟩) q107 q110 :);
        (Transfer.doneBase q103.stage _ q111 :) :); (Transfer.discharge _ _ _ _ _ q102 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 (Type 1) Type) q113 :)
      have q116 := Transfer.doneClose _ _ q115
      let q117 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q99 q37 q116
      let q118 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q37 q39 q117
      have q145 := fun (q119 : ShelfModel.Stage) => have q143 := (fun (q120 : ShelfModel.Sample → Type) (q121 : Rep q119 u.h.I q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q120
        (@Transfer.Prog.models_empty q119) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q122 (@Transfer.tr_std q119 Type Prop) :); have q124 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q142 := (fun (q125 : Reidx q119) (q126 : (i : ShelfModel.Sample) → q120 (q125.run i) → Prop) (q127 : Rep q125.stage q117 q126) => have q130 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q120 (q125.run i)) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx q121 q125) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q120 (q125.run i))
        (@Transfer.Prog.models_empty q125.stage) (Rep.reidx q121 q125) :); have q140 := (fun (q128 : ShelfModel.Sample → Type) (q129 : Rep q125.stage u.d.S q128) => have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q128 q130 q129 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q37 _ q117 _ q126 q131 q127 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q128 q133 q129 :);
        have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q120 (q125.run i) × q128 i)
        (@Transfer.Prog.models_empty q125.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q136 (@Transfer.tr_std q125.stage Type Prop) :);
        have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q137 :); have q139 := (@Transfer.Prog.fits q125.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i =>
        ρ.2 i.1) q118 q60 (fun i => ⟨⟨⟨PUnit.unit, q120 (q125.run i)⟩, q128 i⟩, q126 i⟩) q132 q138 :); (Transfer.doneBase q125.stage _ q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125.stage (Type 1) Type) q140 :) :);
        (Transfer.discharge _ _ q37 _ _ q124 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q119 (Type 1) Type) q143 :)
      have q146 := Transfer.doneClose _ _ q145
      let q147 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q118 q60 q146
      have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q165 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i)) (q7 : Rep q5.stage i q6) =>
        have q163 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage j q9) => have q11 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q7 q8) q10) :); have q162 := (fun
        (q12 : Reidx q8.stage) (q13 : ∀ (i : ShelfModel.Sample), ¬q6 (q8.run (q12.run i)) = q9 (q12.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q5.run (q8.run (q12.run i))))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q12) :); have q160 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q12.stage u.d.S q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q5.run (q8.run (q12.run i))) × q14 i)
        (@Transfer.Prog.models_empty q12.stage) q19 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q21 :); have q158 := (fun (q23 : Reidx q12.stage) (q24 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run (q8.run
        (q12.run (q23.run i)))) × q14 (q23.run i))) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q12) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q5.run (q8.run
        (q12.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q14 (q23.run i)) q28 (Rep.reidx q15 q23) :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i))
        (@Transfer.Prog.models_empty q23.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)) q31 q30 :);
        have q33 := (@Transfer.tr_std q23.stage StationField (field u.d) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q25 _ (fun i => field u.d) q32 q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)) q34 q30 :); have q36 := (@Transfer.Prog.models_assumeProof q23.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q20) q20) q25) q20) q16 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)⟩, q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)⟩, field u.d⟩, q2 (q5.run
        (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)⟩) q24 q35 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ q57 _ (@Transfer.Prog.models_push _ _ _ _ q38 i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q23.stage) q27) (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (Rep.reidx q7 q8) q12) q23)) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q5.run (q8.run (q12.run
        (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q14 (q23.run i)) q91 (Rep.reidx q15 q23) :); have q93 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → Prop) q37 _ q58 _ (fun i j => j = q6 (q8.run (q12.run (q23.run i)))) q92 q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q25 _ (fun i => field u.d) q31 q33 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q60 _ q89 _ (fun i i_1 => i_1.1 = q6 (q8.run (q12.run (q23.run i)))) q94 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q93) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.panelMask._proof_1 q25 q20 q89) _ q95 :); have q98 := (@Transfer.Prog.models_push q23.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q97 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q20) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q20) q20) q25) q20) q16) (pane u i) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)⟩, q2 (q5.run (q8.run
        (q12.run (q23.run i)))) × q14 (q23.run i)⟩, field u.d⟩, q2 (q5.run (q8.run (q12.run (q23.run i)))) × q14 (q23.run i)⟩, q24 i⟩) (fun (x62 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q8.run (q12.run (q23.run x62)))) × q14
        (q23.run x62)) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q6 (q8.run (q12.run (q23.run x62))) then 1 else 0)) q36 q96 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ q116 _
        (@Transfer.Prog.models_push _ _ _ _ q38 j _ _ q91 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q9 q10 q12) q23)) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q37 _ q117 _ (fun i j => j = q9 (q12.run
        (q23.run i))) q92 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q60 _ q147 _ (fun i i_1 => i_1.1 = q9 (q12.run (q23.run i))) q94 (Transfer.Prog.rep_read _ _ _ _ _ q146 _ q149) :);
        have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q25 q20 q147) _ q150 :); have q152 := (@Transfer.Prog.models_push q23.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q97
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q97 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q20) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q20) q20) q25) q20) q16) (pane u i)) (pane u j) (fun (x75 : ShelfModel.Sample) => @Sigma.mk
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q12.run (q23.run x75)))) × q14
        (q23.run x75)⟩, q2 (q5.run (q8.run (q12.run (q23.run x75)))) × q14 (q23.run x75)⟩, field u.d⟩, q2 (q5.run (q8.run (q12.run (q23.run x75)))) × q14 (q23.run x75)⟩, q24 x75⟩) (@Matrix.diagonal (q2 (q5.run (q8.run (q12.run
        (q23.run x75)))) × q14 (q23.run x75)) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q6 (q8.run (q12.run (q23.run x75))) then 1 else 0))) (fun (x75 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run
        (q8.run (q12.run (q23.run x75)))) × q14 (q23.run x75)) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q9 (q12.run (q23.run x75)) then 1 else 0)) q98 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instZeroElMat._proof_1 q25 q20 q20) _ q34 :); have q154 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q152) q153 :); have q156 := (fun (q155 : ShelfModel.Sample) => q0 _ (q13 (q23.run q155)) _
        (q24 q155) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q154 q156) :) :); (Transfer.dischargeProof _ _ _ (id q16) _ (Transfer.tr_fact (IsHFinite q20) _ q22) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12.stage (Type 1) Type) q160 :) :); (Transfer.dischargeProof _ _ _ h _ q11 q162 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q163 :) :); (Transfer.discharge _ _ _ _ _ q3 q165 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q166 :)
      exact Transfer.doneClose _ _ q168); clear i j h; intro capture i j h capture capture)
  ext ⟨a,x⟩ b
  by_cases e : a = i <;> simp [Matrix.diagonal_apply,e]
  grind

def liftPerm (p : HPerm u.h.I) : HPerm u.params.L :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) ≃ (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (fun ρ => Equiv.prodCongr (delta% ρ.2) (Equiv.refl (delta% (delta% ρ.1).2))) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (HPerm u.h.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) p) (HPerm (params u).L) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q15 := (params u).L
       have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage p q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
         (Rep.reidx q3 q7) :); have q23 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage u.d.S q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q10 q12 q11 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm u.h.I) _ p _ q8 q13 q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q10 q16 q11 :);
         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15 _ (fun i => q2 (q7.run i) × q10 i)
         (@Transfer.Prog.models_empty q7.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15 _ (fun i => q2 (q7.run i) × q10 i) q19 q18 :); have q21 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 × ρ.1.2 ≃ ρ.1.1.2 × ρ.1.2) (fun ρ => Equiv.prodCongr ρ.2
         (Equiv.refl ρ.1.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm u.h.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) p) (HPerm q15) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q10 i⟩, q8 i⟩) q14 q21 :); (Transfer.doneBase q7.stage _ q22 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q23 :) :); (Transfer.discharge _ _ (HPerm u.h.I) _ _ q6 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
       exact Transfer.doneClose _ _ q28))

def swing (p : HPerm u.h.I) : u.params.mat :=
  u.params.k.pm (u.liftPerm p)

def swapMat (i j : u.h.I) : u.params.mat :=
  u.swing (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => Equiv.Perm (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Equiv.swap (delta% (delta% ρ.1).2) (delta% ρ.2))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) u.h.I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2)) u.h.I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) i) j) (HPerm u.h.I) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
                 have q17 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _
                 (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) u.h.I _ i _ (fun i => q5 (q7.run i)) q10
                 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) u.h.I _ j _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run
                 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run (q7.run i))) q13
                 (Rep.reidx (Rep.reidx q3 q4) q7) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :); have q16 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ =>
                 Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.swap ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) u.h.I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) i) j) (HPerm u.h.I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q15 :);
                 (Transfer.doneBase q7.stage _ q16 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q17 :) :); (Transfer.discharge _ _ _ _ _ q3 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
               exact Transfer.doneClose _ _ q22)))

theorem send_gate_swing (g : Gate) :
    u.send (Op.gate g) = u.swing (u.h.move (std g)) := by
  rw [u.send_gate]
  (suffices q0 : ∀ (capture : Type), ∀ (x4 : Type), ∀ (x5 : Gate → capture ≃ capture), @Eq (Matrix (capture × x4) (capture × x4) (field u.d).K) (DFunLike.coe Matrix.of fun i j => if i.1 = DFunLike.coe (x5 g) j.1 ∧ i.2 = j.2 then 1 else 0)
     (@DFunLike.coe ((capture × x4 → capture × x4 → (field u.d).K) ≃ Matrix (capture × x4) (capture × x4) (field u.d).K) (capture × x4 → capture × x4 → (field u.d).K) (fun x => Matrix (capture × x4) (capture × x4) (field u.d).K) _ Matrix.of
     (fun (i : capture × x4) => fun (j : capture × x4) => @ite ((field u.d).K) (i = DFunLike.coe (Equiv.prodCongr (x5 g) (Equiv.refl x4)) j) (propDecidable (i = DFunLike.coe (Equiv.prodCongr (x5 g) (Equiv.refl x4)) j)) (@OfNat.ofNat
     ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := fixed Gate
      let q17 := Arr q7 (HPerm u.h.I)
      let q35 := (params u).L
      let q42 := (params u).k
      have q51 := fun (q18 : ShelfModel.Stage) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => Gate) (@Transfer.Prog.models_empty q18) (@Transfer.tr_std q18 Type Gate) :); have q49 := (fun
        (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 u.h.I q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q19 i ≃ q19 i) q21 q24 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q48 := (fun (q27 : Reidx q18) (q28 : (i : ShelfModel.Sample) → Gate → q19 (q27.run i) ≃ q19 (q27.run i)) (q29 : Rep q27.stage u.h.move q28) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q19 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q20 q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
        (fun i => q19 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q20 q27) :); have q41 := (@Transfer.tr_std q27.stage StationField (field u.d) :); have q46 := (fun (q30 : ShelfModel.Sample → Type)
        (q31 : Rep q27.stage u.d.S q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q30 q32 q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) q17 _ u.h.move _ q28 q33 q29 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q30 q36 q31 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _
        (fun i => q19 (q27.run i) × q30 i) (@Transfer.Prog.models_empty q27.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q19 (q27.run i) × q30 i) q39 q38 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q42 _ (fun i => field u.d) q40 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q43 :);
        have q45 := (@Transfer.Prog.fits q27.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gate → ρ.1.2 ≃ ρ.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => DFunLike.coe Matrix.of fun i j =>
        if i.1 = DFunLike.coe (ρ.2 g) j.1 ∧ i.2 = j.2 then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) u.h.move) (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q19 (q27.run i)⟩, q30 i⟩, q28 i⟩) q34 q44 :); (Transfer.doneBase q27.stage _ q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage (Type 1) Type) q46 :) :); (Transfer.discharge _ _ q17 _ _ q26 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q49 :)
      let q56 := HPerm u.h.I
      let q57 := ieval u.h.move (std g)
      have q87 := fun (q61 : ShelfModel.Stage) => have q85 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q61 u.h.I q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q62
        (@Transfer.Prog.models_empty q61) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q65 :); have q84 := (fun
        (q67 : Reidx q61) (q68 : (i : ShelfModel.Sample) → q62 (q67.run i) ≃ q62 (q67.run i)) (q69 : Rep q67.stage q57 q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q62 (q67.run i))
        (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :);
        have q82 := (fun (q70 : ShelfModel.Sample → Type) (q71 : Rep q67.stage u.d.S q70) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q70 q72 q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) q56 _ q57 _ q68 q73 q69 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q70 q75 q71 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q62 (q67.run i) × q70 i) (@Transfer.Prog.models_empty q67.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q62
        (q67.run i) × q70 i) q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q67.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
        ρ.1.1.2 × ρ.1.2 ≃ ρ.1.1.2 × ρ.1.2) (fun ρ => Equiv.prodCongr ρ.2 (Equiv.refl ρ.1.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) q56 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) q57) (HPerm q35) (fun i => ⟨⟨⟨PUnit.unit, q62 (q67.run i)⟩, q70 i⟩, q68 i⟩) q74 q80 :); (Transfer.doneBase q67.stage _ q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage (Type 1) Type) q82 :) :); (Transfer.discharge _ _ q56 _ _ q66 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q85 :)
      have q106 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => Gate) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Gate) :); have q104 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm u.h.I) _ (fun i => q2 i ≃ q2 i) q8 q11 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q102 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q101 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Gate → q2
        (q14.run i) ≃ q2 (q14.run i)) (q16 : Rep q14.stage u.h.move q15) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run i)) q52 (Rep.reidx q6 q14) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Gate → ρ.1.2 ≃ ρ.1.2) q17 _ u.h.move _ q15 q53 q16 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q2 (q14.run i) × q5 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14)) (Rep.reidx q6 q14))) :); have q59 := (@Transfer.tr_std q14.stage StationField (field u.d) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q42 _ (fun i =>
        field u.d) q58 q59 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => Gate) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type Gate) :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q56 _ (fun i => q2 (q14.run i) ≃ q2 (q14.run i)) q88 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14)) (Rep.reidx q3 q14))) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q7 q56) _ u.h.move _ q15 q89 q16 :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q7 _ (std g) _ (fun i => g) q90 (@Transfer.tr_std q14.stage Gate g) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q56 u.h.move (std g)) _ q91 :);
        have q93 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) q56 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty u.h.I) u.d.S) q57 (fun i => ⟨⟨PUnit.unit, q2 (q14.run i)⟩, q5 (q14.run i)⟩) (fun i => q15 i g) q53 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q93 :);
        have q95 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm q35) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q35) q42) (liftPerm u q57) (fun i => ⟨⟨PUnit.unit, q2 (q14.run i) × q5 (q14.run i)⟩, field u.d⟩) (fun i => Equiv.prodCongr (q15 i g) (Equiv.refl (q5
        (q14.run i)))) q60 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.pm._proof_1 q42 q35 (liftPerm u q57)) _ q95 :); have q99 := (fun (q97 : ShelfModel.Sample) => q0 (q2 (q14.run q97)) (q5 (q14.run q97)) (q15 q97) :);
        have q100 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (swing u q57) _ _ q55 q96) q99 :); (Transfer.doneBase q14.stage _ q100 :) :); (Transfer.discharge _ _ q17 _ _ q13 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q104 :)
      exact Transfer.doneClose _ _ q106); intro capture capture capture)
  ext ⟨i,a⟩ ⟨j,b⟩
  simp

theorem swing_pane (p : HPerm u.h.I) (i : u.h.I) :
    u.swing p * u.pane i = u.pane (p i) * u.swing p := by
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : Type), ∀ (x6 : Finite (capture × x5)), ∀ (x7 : capture ≃ capture), ∀ (x8 : capture), @Eq (Matrix (capture × x5) (capture × x5) (field u.d).K) (@HMul.hMul (Matrix (capture × x5) (capture × x5)
     (field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x5) (capture × x5) (capture × x5) ((field u.d).K)
     (@Fintype.ofFinite (capture × x5) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
     (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
     (⟨⟨⟨⟨⟨PUnit.unit, capture × x5⟩, capture × x5⟩, field u.d⟩, capture × x5⟩, x6⟩) (@DFunLike.coe ((capture × x5 → capture × x5 → (field u.d).K) ≃ Matrix (capture × x5) (capture × x5) (field u.d).K)
     (capture × x5 → capture × x5 → (field u.d).K) (fun x => Matrix (capture × x5) (capture × x5) (field u.d).K) _ Matrix.of (fun (x9 : capture × x5) => fun (j : capture × x5) => @ite ((field u.d).K) (x9 = DFunLike.coe (Equiv.prodCongr x7
     (Equiv.refl x5)) j) (propDecidable (x9 = DFunLike.coe (Equiv.prodCongr x7 (Equiv.refl x5)) j)) (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne)))
     (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) (@Matrix.diagonal (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x9 : capture × x5) => @ite ((field u.d).K) ((fun i =>
     (fun j => j = x8) i.1) x9) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0
     ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field))))))))))))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     (@DFunLike.coe ((capture × x5 → capture × x5 → (field u.d).K) ≃ Matrix (capture × x5) (capture × x5) (field u.d).K) (capture × x5 → capture × x5 → (field u.d).K) (fun x => Matrix (capture × x5) (capture × x5) (field u.d).K) _ Matrix.of
     (fun (x9 : capture × x5) => fun (j : capture × x5) => @ite ((field u.d).K) (x9 = DFunLike.coe (Equiv.prodCongr x7 (Equiv.refl x5)) j) (propDecidable (x9 = DFunLike.coe (Equiv.prodCongr x7 (Equiv.refl x5)) j)) (@OfNat.ofNat
     ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@Matrix.diagonal (capture × x5)
     ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x9 : capture × x5) => @ite ((field u.d).K) ((fun i => (fun j => j = x8) i.1) x9) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) (@HMul.hMul (Matrix (capture × x5) (capture × x5) (field u.d).K) (Matrix
     (capture × x5) (capture × x5) (field u.d).K) (Matrix (capture × x5) (capture × x5) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x5) (capture × x5) (capture × x5) ((field u.d).K) (@Fintype.ofFinite
     (capture × x5) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
     Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
     (⟨⟨⟨⟨⟨PUnit.unit, capture × x5⟩, capture × x5⟩, field u.d⟩, capture × x5⟩, x6⟩) (@Matrix.diagonal (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x9 : capture × x5) => @ite ((field u.d).K) ((fun i =>
     (fun j => j = DFunLike.coe x7 x8) i.1) x9) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0)
     (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
     ((field u.d).K) ((field u.d).field))))))))))) (@DFunLike.coe ((capture × x5 → capture × x5 → (field u.d).K) ≃ Matrix (capture × x5) (capture × x5) (field u.d).K) (capture × x5 → capture × x5 → (field u.d).K) (fun x => Matrix
     (capture × x5) (capture × x5) (field u.d).K) _ Matrix.of (fun (x9 : capture × x5) => fun (j : capture × x5) => @ite ((field u.d).K) (x9 = DFunLike.coe (Equiv.prodCongr x7 (Equiv.refl x5)) j) (propDecidable (x9 = DFunLike.coe
     (Equiv.prodCongr x7 (Equiv.refl x5)) j)) (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0
     ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field))))))))))))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
     (@Matrix.diagonal (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x9 : capture × x5) => @ite ((field u.d).K) ((fun i => (fun j => j = DFunLike.coe x7 x8) i.1) x9) _ (@OfNat.ofNat
     ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@DFunLike.coe
     ((capture × x5 → capture × x5 → (field u.d).K) ≃ Matrix (capture × x5) (capture × x5) (field u.d).K) (capture × x5 → capture × x5 → (field u.d).K) (fun x => Matrix (capture × x5) (capture × x5) (field u.d).K) _ Matrix.of (fun
     (x9 : capture × x5) => fun (j : capture × x5) => @ite ((field u.d).K) (x9 = DFunLike.coe (Equiv.prodCongr x7 (Equiv.refl x5)) j) (propDecidable (x9 = DFunLike.coe (Equiv.prodCongr x7 (Equiv.refl x5)) j)) (@OfNat.ofNat ((field u.d).K)
     (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.h.I
      have q8 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx q5 u.h.idx) (@instHFiniteOfHIdx u.d.S u.d.idx)
      let q9 := (params u).L
      let q26 := (params u).k
      have q27 := @NF.instHMulElMatOfHFinite._proof_2 q26 q9 _ q9 q8 (swing u p) (pane u i)
      let q59 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5
      let q60 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q59 u.d.S
      have q67 := fun (q39 : ShelfModel.Stage) => have q65 := (fun (q40 : ShelfModel.Sample → Type) (q41 : Rep q39 q5 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q40 (@Transfer.Prog.models_empty q39) q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q40 q42 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q43 :); have q64 := (fun (q45 : Reidx q39) (q46 : (i : ShelfModel.Sample) → q40
        (q45.run i) ≃ q40 (q45.run i)) (q47 : Rep q45.stage p q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q40 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q41 q45) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q40 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q41 q45) :); have q62 := (fun (q48 : ShelfModel.Sample → Type)
        (q49 : Rep q45.stage u.d.S q48) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q48 q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm q5) _ p _ q46 q51 q47 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q48 q53 q49 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _
        (fun i => q40 (q45.run i) × q48 i) (@Transfer.Prog.models_empty q45.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q40 (q45.run i) × q48 i) q56 q55 :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q57 :); have q61 := (@Transfer.Prog.fits q45.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 × ρ.1.2 ≃ ρ.1.1.2 × ρ.1.2)
        (fun ρ => Equiv.prodCongr ρ.2 (Equiv.refl ρ.1.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm q5) q60 p) (HPerm q9) (fun i => ⟨⟨⟨PUnit.unit, q40 (q45.run i)⟩, q48 i⟩, q46 i⟩) q52 q58 :);
        (Transfer.doneBase q45.stage _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage (Type 1) Type) q62 :) :); (Transfer.discharge _ _ (HPerm q5) _ _ q44 q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 1) Type) q65 :)
      let q72 := NF.mat q26 q9 q9
      let q74 := IPred q5
      let q75 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q5 q59 i
      have q91 := fun (q76 : ShelfModel.Stage) => have q89 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 q5 q77) => have q88 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → q77 (q79.run i))
        (q81 : Rep q79.stage i q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) q5 _ i _ q80 q82 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q84 (@Transfer.tr_std q79.stage Type Prop) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :);
        have q87 := (@Transfer.Prog.fits q79.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q75 q74 (fun i => ⟨⟨PUnit.unit, q77 (q79.run i)⟩, q80 i⟩) q83 q86 :);
        (Transfer.doneBase q79.stage _ q87 :) :); (Transfer.discharge _ _ _ _ _ q78 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q89 :)
      have q92 := Transfer.doneClose _ _ q91
      let q93 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q75 q74 q92
      let q94 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q74 q60 q93
      let q95 := IPred q9
      have q122 := fun (q96 : ShelfModel.Stage) => have q120 := (fun (q97 : ShelfModel.Sample → Type) (q98 : Rep q96 q5 q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q97 (@Transfer.Prog.models_empty q96) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q99 (@Transfer.tr_std q96 Type Prop) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q119 := (fun
        (q102 : Reidx q96) (q103 : (i : ShelfModel.Sample) → q97 (q102.run i) → Prop) (q104 : Rep q102.stage q93 q103) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q97 (q102.run i))
        (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q98 q102) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q97 (q102.run i)) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q98 q102) :);
        have q117 := (fun (q105 : ShelfModel.Sample → Type) (q106 : Rep q102.stage u.d.S q105) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q105 q107 q106 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Prop) q74 _ q93 _ q103 q108 q104 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q105 q110 q106 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q111 :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q97 (q102.run i) × q105 i) (@Transfer.Prog.models_empty q102.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _
        (fun i => Prop) q113 (@Transfer.tr_std q102.stage Type Prop) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q114 :); have q116 := (@Transfer.Prog.fits q102.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q94 q95 (fun i => ⟨⟨⟨PUnit.unit, q97 (q102.run i)⟩, q105 i⟩, q103 i⟩) q109 q115 :);
        (Transfer.doneBase q102.stage _ q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage (Type 1) Type) q117 :) :); (Transfer.discharge _ _ q74 _ _ q101 q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 (Type 1) Type) q120 :)
      have q123 := Transfer.doneClose _ _ q122
      let q124 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q94 q95 q123
      have q132 := @NF.instHMulElMatOfHFinite._proof_2 q26 q9 _ q9 q8 (pane u (HEquiv.eval p i)) (swing u p)
      let q133 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q5 q59 (HEquiv.eval p i)
      have q149 := fun (q134 : ShelfModel.Stage) => have q147 := (fun (q135 : ShelfModel.Sample → Type) (q136 : Rep q134 q5 q135) => have q146 := (fun (q137 : Reidx q134) (q138 : (i : ShelfModel.Sample) → q135 (q137.run i))
        (q139 : Rep q137.stage (HEquiv.eval p i) q138) => have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q135 (q137.run i)) (@Transfer.Prog.models_empty q137.stage) (Rep.reidx q136 q137) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q5 _ (HEquiv.eval p i) _ q138 q140 q139 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q135 (q137.run i))
        (@Transfer.Prog.models_empty q137.stage) (Rep.reidx q136 q137) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q142 (@Transfer.tr_std q137.stage Type Prop) :);
        have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q145 := (@Transfer.Prog.fits q137.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q133 q74 (fun i =>
        ⟨⟨PUnit.unit, q135 (q137.run i)⟩, q138 i⟩) q141 q144 :); (Transfer.doneBase q137.stage _ q145 :) :); (Transfer.discharge _ _ _ _ _ q136 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134 (Type 1) Type) q147 :)
      have q150 := Transfer.doneClose _ _ q149
      let q151 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q133 q74 q150
      let q152 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q74 q60 q151
      have q179 := fun (q153 : ShelfModel.Stage) => have q177 := (fun (q154 : ShelfModel.Sample → Type) (q155 : Rep q153 q5 q154) => have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q154
        (@Transfer.Prog.models_empty q153) q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q156 (@Transfer.tr_std q153 Type Prop) :); have q158 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q157 :); have q176 := (fun (q159 : Reidx q153) (q160 : (i : ShelfModel.Sample) → q154 (q159.run i) → Prop) (q161 : Rep q159.stage q151 q160) => have q164 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.h.I _ (fun i => q154 (q159.run i)) (@Transfer.Prog.models_empty q159.stage) (Rep.reidx q155 q159) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q154 (q159.run i))
        (@Transfer.Prog.models_empty q159.stage) (Rep.reidx q155 q159) :); have q174 := (fun (q162 : ShelfModel.Sample → Type) (q163 : Rep q159.stage u.d.S q162) => have q165 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q162 q164 q163 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q74 _ q151 _ q160 q165 q161 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q162 q167 q163 :);
        have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q154 (q159.run i) × q162 i)
        (@Transfer.Prog.models_empty q159.stage) q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q170 (@Transfer.tr_std q159.stage Type Prop) :);
        have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q171 :); have q173 := (@Transfer.Prog.fits q159.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i =>
        ρ.2 i.1) q152 q95 (fun i => ⟨⟨⟨PUnit.unit, q154 (q159.run i)⟩, q162 i⟩, q160 i⟩) q166 q172 :); (Transfer.doneBase q159.stage _ q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q159.stage (Type 1) Type) q174 :) :);
        (Transfer.discharge _ _ q74 _ _ q158 q176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q153 (Type 1) Type) q177 :)
      have q180 := Transfer.doneClose _ _ q179
      let q181 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q152 q95 q180
      have q206 := fun (q1 : ShelfModel.Stage) => have q204 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q202 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 u.d.S q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 i × q6 i) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q13 :);
        have q200 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), Finite (q2 (q15.run i) × q6 (q15.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q15.run i))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q15.run i)) q17 (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q18 :); have q199 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → q2 (q15.run (q20.run i)) ≃ q2 (q15.run (q20.run i))) (q22 : Rep q20.stage p q21) => have q197 := (fun
        (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → q2 (q15.run (q20.run (q23.run i)))) (q25 : Rep q23.stage i q24) => have q29 := (fun (q28 : ShelfModel.Sample) => q16 (q20.run (q23.run q28)) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q15.run (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q20) q23) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q6 (q15.run (q20.run (q23.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q20) q23) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))) q33 q32 :); have q35 := (@Transfer.tr_std q23.stage StationField (field u.d) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q26 _ (fun i => field u.d) q34 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q2 (q15.run (q20.run
        (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))) q36 q32 :); have q38 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9) q9) q26) q9) q8 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run
        (q23.run i)))⟩, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))⟩, field u.d⟩, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))⟩) q29 q37 :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ (@Transfer.Prog.models_push _ _ _ _ q60 p _ _ (@Transfer.Prog.models_push _ _ _ q4 q59 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q20) q23)) (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q20) q23)) (@Rep.reidx _ _ _ p q21 q22 q23)) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q26 _ (fun i => field u.d) q33 q35 :); have q70 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm q9) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9) q26) (liftPerm u p) (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q20.run (q23.run i))) × q6
        (q15.run (q20.run (q23.run i)))⟩, field u.d⟩) (fun i => Equiv.prodCongr (q21 (q23.run i)) (Equiv.refl (q6 (q15.run (q20.run (q23.run i)))))) q69 q68 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.pm._proof_1 q26 q9
        (liftPerm u p)) _ q70 :); have q73 := (@Transfer.Prog.models_push q23.stage ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q72
        (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q9) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ =>
        Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q9) q9) q26) q9) q8) (swing u p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))⟩, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run
        (q23.run i)))⟩, field u.d⟩, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))⟩, q16 (q20.run (q23.run i))⟩) (fun (x50 : ShelfModel.Sample) => @DFunLike.coe ((q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run
        (q20.run (q23.run x50))) → q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50))) → (field u.d).K) ≃ Matrix (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (q2 (q15.run (q20.run
        (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (field u.d).K) (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50))) → q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run
        (q23.run x50))) → (field u.d).K) (fun x => Matrix (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (field u.d).K) _ Matrix.of
        (fun (x51 : q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) => fun (j : q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) => @ite ((field u.d).K) (x51 = DFunLike.coe
        (Equiv.prodCongr (q21 (q23.run x50)) (Equiv.refl (q6 (q15.run (q20.run (q23.run x50)))))) j) (propDecidable (x51 = DFunLike.coe (Equiv.prodCongr (q21 (q23.run x50)) (Equiv.refl (q6 (q15.run (q20.run
        (q23.run x50)))))) j)) 1 0)) q38 q71 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q15.run (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q20) q23) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q6 (q15.run (q20.run (q23.run i)))) q125 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q20) q23) :);
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ q92 _ (@Transfer.Prog.models_push _ _ _ q5 q59 i _ q24 q125 q25) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q74 _ q93 _ (fun i j => j = q24 i) q126 q127 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q95 _ q124 _ (fun i i_1 => i_1.1 = q24 i) q69 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q128) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.panelMask._proof_1 q26 q9 q124) _ q129 :); have q131 := (@Transfer.Prog.models_push q23.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q72
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q72 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q9) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q9) q9) q26) q9) q8) (swing u p)) (pane u i) (fun (x67 : ShelfModel.Sample) => @Sigma.mk
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run
        (q23.run x67)))⟩, q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))⟩, field u.d⟩, q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))⟩, q16 (q20.run (q23.run x67))⟩) (@DFunLike.coe
        ((q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67))) → q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67))) → (field u.d).K) ≃ Matrix (q2 (q15.run (q20.run (q23.run x67))) × q6
        (q15.run (q20.run (q23.run x67)))) (q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))) (field u.d).K) (q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67))) → q2 (q15.run (q20.run
        (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67))) → (field u.d).K) (fun x => Matrix (q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))) (q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run
        (q23.run x67)))) (field u.d).K) _ Matrix.of (fun (x68 : q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))) => fun (j : q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))) => @ite
        ((field u.d).K) (x68 = DFunLike.coe (Equiv.prodCongr (q21 (q23.run x67)) (Equiv.refl (q6 (q15.run (q20.run (q23.run x67)))))) j) (propDecidable (x68 = DFunLike.coe (Equiv.prodCongr (q21 (q23.run x67)) (Equiv.refl (q6 (q15.run
        (q20.run (q23.run x67)))))) j)) 1 0))) (fun (x67 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q15.run (q20.run (q23.run x67))) × q6 (q15.run (q20.run (q23.run x67)))) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i =>
        if i.1 = q24 x67 then 1 else 0)) q73 q130 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q15.run (q20.run (q23.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q20) q23) :);
        have q183 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q5 q5) _ p _ (fun i => q21 (q23.run i)) q182 (Rep.reidx q22 q23) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ i _ q24 q183 q25 :);
        have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q5 q5 p i) _ q184 :); have q186 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q5 q59 (HEquiv.eval p i) (fun i =>
        ⟨PUnit.unit, q2 (q15.run (q20.run (q23.run i)))⟩) (fun i => DFunLike.coe (q21 (q23.run i)) (q24 i)) q125 q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q74 _ q151 _ (fun i j => j = DFunLike.coe (q21
        (q23.run i)) (q24 i)) q126 (Transfer.Prog.rep_read _ _ _ _ _ q150 _ q186) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q95 _ q181 _ (fun i i_1 => i_1.1 = DFunLike.coe (q21 (q23.run i)) (q24 i)) q69
        (Transfer.Prog.rep_read _ _ _ _ _ q180 _ q187) :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q26 q9 q181) _ q188 :); have q190 := (@Transfer.Prog.models_push q23.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q72 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q9) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q9) q9) q26) q9) q8) (pane u (HEquiv.eval p i)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))⟩, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run
        (q20.run (q23.run i)))⟩, field u.d⟩, q2 (q15.run (q20.run (q23.run i))) × q6 (q15.run (q20.run (q23.run i)))⟩, q16 (q20.run (q23.run i))⟩) (fun (x85 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q15.run (q20.run (q23.run x85))) × q6
        (q15.run (q20.run (q23.run x85)))) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = DFunLike.coe (q21 (q23.run x85)) (q24 x85) then 1 else 0)) q38 q189 :); have q191 := (@Transfer.Prog.models_push q23.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q72
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q72 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q9) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q9) q9) q26) q9) q8) (pane u (HEquiv.eval p i))) (swing u p) (fun (x86 : ShelfModel.Sample) => @Sigma.mk
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q20.run (q23.run x86))) × q6 (q15.run (q20.run
        (q23.run x86)))⟩, q2 (q15.run (q20.run (q23.run x86))) × q6 (q15.run (q20.run (q23.run x86)))⟩, field u.d⟩, q2 (q15.run (q20.run (q23.run x86))) × q6 (q15.run (q20.run (q23.run x86)))⟩, q16 (q20.run (q23.run x86))⟩)
        (@Matrix.diagonal (q2 (q15.run (q20.run (q23.run x86))) × q6 (q15.run (q20.run (q23.run x86)))) ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = DFunLike.coe (q21 (q23.run x86)) (q24 x86) then 1 else 0))) (fun
        (x50 : ShelfModel.Sample) => @DFunLike.coe ((q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50))) → q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50))) → (field u.d).K) ≃ Matrix (q2
        (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (field u.d).K) (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run
        (q23.run x50))) → q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50))) → (field u.d).K) (fun x => Matrix (q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (q2 (q15.run (q20.run
        (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) (field u.d).K) _ Matrix.of (fun (x51 : q2 (q15.run (q20.run (q23.run x50))) × q6 (q15.run (q20.run (q23.run x50)))) => fun (j : q2 (q15.run (q20.run (q23.run x50))) × q6
        (q15.run (q20.run (q23.run x50)))) => @ite ((field u.d).K) (x51 = DFunLike.coe (Equiv.prodCongr (q21 (q23.run x50)) (Equiv.refl (q6 (q15.run (q20.run (q23.run x50)))))) j) (propDecidable (x51 = DFunLike.coe (Equiv.prodCongr (q21
        (q23.run x50)) (Equiv.refl (q6 (q15.run (q20.run (q23.run x50)))))) j)) 1 0)) q190 q71 :); have q192 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q131) (Transfer.Prog.rep_read _ _ _ _ _ q132 _ q191) :);
        have q195 := (fun (q193 : ShelfModel.Sample) => q0 _ _ (q16 (q20.run (q23.run q193))) (q21 (q23.run q193)) (q24 q193) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q192 q195) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q15) q20) q197 :) :); (Transfer.discharge _ _ (HPerm q5) _ _ q19 q199 :) :); (Transfer.dischargeProof _ _ _ (id q8) _ (Transfer.tr_fact (IsHFinite q9) _ q14) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q204 :)
      exact Transfer.doneClose _ _ q206); clear p i; intro capture capture capture p i)
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases e : a = p b <;> simp [e]
  split_ifs <;> rfl

theorem swapMat_sq (i j : u.h.I) : u.swapMat i j * u.swapMat i j = 1 := by
  unfold swapMat swing
  rw [← NF.pm_mul]
  convert u.params.k.pm_one (I:=u.params.L) using 2
  (suffices q0 : ∀ (capture capture_1 : Type) (i j : capture), Equiv.trans (Equiv.prodCongr (Equiv.swap i j) (Equiv.refl capture_1)) (Equiv.prodCongr (Equiv.swap i j) (Equiv.refl capture_1)) = Equiv.refl (capture × capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := (params u).L
      let q13 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) u.h.I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) i) j
      let q14 := HPerm u.h.I
      have q36 := fun (q15 : ShelfModel.Stage) => have q34 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 u.h.I q16) => have q33 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → q16 (q18.run i))
        (q20 : Rep q18.stage i q19) => have q31 := (fun (q21 : Reidx q18.stage) (q22 : (i : ShelfModel.Sample) → q16 (q18.run (q21.run i))) (q23 : Rep q21.stage j q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ u.h.I _ (fun i => q16 (q18.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q17 q18) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) u.h.I _ i _ (fun i =>
        q19 (q21.run i)) q24 (Rep.reidx q20 q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) u.h.I _ j _ q22 q25 q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _
        (fun i => q16 (q18.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q17 q18) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q16 (q18.run
        (q21.run i))) q27 (Rep.reidx (Rep.reidx q17 q18) q21) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :); have q30 := (@Transfer.Prog.fits q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2)
        (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.swap ρ.1.2 ρ.2) q13 q14 (fun i => ⟨⟨⟨PUnit.unit, q16 (q18.run (q21.run i))⟩, q19 (q21.run i)⟩, q22 i⟩) q26 q29 :); (Transfer.doneBase q21.stage _ q30 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q17 q18) q31 :) :); (Transfer.discharge _ _ _ _ _ q17 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q34 :)
      have q37 := Transfer.doneClose _ _ q36
      let q38 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.swap ρ.1.2 ρ.2) q13 q14 q37
      let q39 := liftPerm u q38
      have q72 := fun (q46 : ShelfModel.Stage) => have q70 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 u.h.I q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q47
        (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q47 q49 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q50 :);
        have q69 := (fun (q52 : Reidx q46) (q53 : (i : ShelfModel.Sample) → q47 (q52.run i) ≃ q47 (q52.run i)) (q54 : Rep q52.stage q38 q53) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _
        (fun i => q47 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q48 q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q47 (q52.run i))
        (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q48 q52) :); have q67 := (fun (q55 : ShelfModel.Sample → Type) (q56 : Rep q52.stage u.d.S q55) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ u.d.S _ q55 q57 q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) q14 _ q38 _ q53 q58 q54 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ u.d.S _ q55 q60 q56 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i =>
        q47 (q52.run i) × q55 i) (@Transfer.Prog.models_empty q52.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => q47 (q52.run i) × q55 i) q63 q62 :);
        have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q64 :); have q66 := (@Transfer.Prog.fits q52.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 × ρ.1.2 ≃ ρ.1.1.2 × ρ.1.2)
        (fun ρ => Equiv.prodCongr ρ.2 (Equiv.refl ρ.1.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) q38) (HPerm q12) (fun i => ⟨⟨⟨PUnit.unit, q47 (q52.run i)⟩, q55 i⟩, q53 i⟩) q59 q65 :);
        (Transfer.doneBase q52.stage _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52.stage (Type 1) Type) q67 :) :); (Transfer.discharge _ _ q14 _ _ q51 q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q70 :)
      let q79 := HEquiv q12 q12
      have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q91 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q90 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : Rep q6.stage i q7) => have q88 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → q2 (q6.run (q9.run i))) (q11 : Rep q9.stage j q10) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q6.run (q9.run i))) q40 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))) q43 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q12 _ (fun i => q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))) q44 q42 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q6.run (q9.run i)))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) u.h.I _ i _ (fun i => q7 (q9.run i)) q73 (Rep.reidx q8 q9) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) u.h.I _ j _ q10 q74 q11 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q6.run (q9.run i))) q73 (Rep.reidx
        (Rep.reidx q5 q6) q9) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) q14 _ q38 _ (fun i => Equiv.swap (q7 (q9.run i)) (q10 i)) q76 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q75) :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q77 :); have q80 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q79
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q12) q12) q12) q39 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))⟩, q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))⟩, q2 (q6.run (q9.run i)) × q4 (q6.run
        (q9.run i))⟩) (fun i => Equiv.prodCongr (Equiv.swap (q7 (q9.run i)) (q10 i)) (Equiv.refl (q4 (q6.run (q9.run i))))) q45 q78 :); have q81 := (@Transfer.Prog.models_push q9.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q79 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q79 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q12) q12) q12) q39) q39 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))⟩, q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))⟩, q2 (q6.run (q9.run i)) × q4 (q6.run
        (q9.run i))⟩, Equiv.prodCongr (Equiv.swap (q7 (q9.run i)) (q10 i)) (Equiv.refl (q4 (q6.run (q9.run i))))⟩) (fun i => Equiv.prodCongr (Equiv.swap (q7 (q9.run i)) (q10 i)) (Equiv.refl (q4 (q6.run (q9.run i))))) q80 q78 :);
        have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q12 q12 q12 q39 q39) _ q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q12) _ q43 :); have q86 := (fun (q84 : ShelfModel.Sample) => q0
        (q2 (q6.run (q9.run q84))) (q4 (q6.run (q9.run q84))) (q7 (q9.run q84)) (q10 q84) :); have q87 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (q39 * q39) _ _ _ q82 q83) q86 :); (Transfer.doneBase q9.stage _ q87 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q6) q88 :) :); (Transfer.discharge _ _ _ _ _ q3 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q93 :)
      exact Transfer.doneClose _ _ q95); clear i j; intro capture capture i j)
  ext; all_goals simp

theorem swapMat_pane (i j : u.h.I) :
    u.swapMat i j * u.pane i = u.pane j * u.swapMat i j := by
  let p : HPerm u.h.I := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => Equiv.Perm (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Equiv.swap (delta% (delta% ρ.1).2) (delta% ρ.2))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) u.h.I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2)) u.h.I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) i) j) (HPerm u.h.I) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                (q6 : Rep q4.stage i q5) => have q17 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                ρ.2) u.h.I _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) u.h.I _ j _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q4.run (q7.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q7) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :);
                                have q16 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.swap ρ.1.2 ρ.2) (Transfer.Prog.push
                                ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) u.h.I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) i) j) (HPerm u.h.I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q15 :); (Transfer.doneBase q7.stage _ q16 :) :);
                                (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q17 :) :); (Transfer.discharge _ _ _ _ _ q3 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
                              exact Transfer.doneClose _ _ q22))
  have e : p i = j := by unfold p; (suffices q0 : ∀ (capture : Type), ∀ (x6 : capture), ∀ (x7 : capture), @Eq capture (@DFunLike.coe (capture ≃ capture) capture (fun x => capture) _ (Equiv.swap x6 x7) x6) x7 from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q4 := u.h.I
                                       let q11 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                         (GermKit.U.standard Type) Transfer.Prog.empty q4) i) j
                                       have q33 := fun (q12 : ShelfModel.Stage) => have q31 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 q4 q13) => have q30 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → q13
                                         (q15.run i)) (q17 : Rep q15.stage i q16) => have q28 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q13 (q15.run (q18.run i))) (q20 : Rep q18.stage j q19) =>
                                         have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                                         (Rep.reidx q14 q15) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q4 _ i _ (fun i => q16 (q18.run i)) q21 (Rep.reidx q17 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.2) q4 _ j _ q19 q22 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage)
                                         (Rep.reidx (Rep.reidx q14 q15) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q13 (q15.run (q18.run i))) q24 (Rep.reidx
                                         (Rep.reidx q14 q15) q18) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2)
                                         (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.swap ρ.1.2 ρ.2) q11 (HPerm q4) (fun i => ⟨⟨⟨PUnit.unit, q13 (q15.run (q18.run i))⟩, q16 (q18.run i)⟩, q19 i⟩) q23 q26 :);
                                         (Transfer.doneBase q18.stage _ q27 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q15) q28 :) :); (Transfer.discharge _ _ _ _ _ q14 q30 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q31 :)
                                       have q34 := Transfer.doneClose _ _ q33
                                       let q35 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.swap ρ.1.2 ρ.2) q11 (HPerm q4) q34
                                       have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q51 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i))
                                         (q7 : Rep q5.stage i q6) => have q49 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage j q9) => have q36 := (Transfer.Prog.models_push _
                                         (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :);
                                         have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q4 _ i _ (fun i => q6 (q8.run i)) q36 (Rep.reidx q7 q8) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ j _ q9 q37 q10 :);
                                         have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :);
                                         have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q8.run i))) q39 (Rep.reidx (Rep.reidx q3 q5) q8) :);
                                         have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q4 q4) _ q35 _ (fun i => Equiv.swap (q6 (q8.run i)) (q9 i)) q40 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q38) :);
                                         have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ i _ (fun i => q6 (q8.run i)) q41 (Rep.reidx q7 q8) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@HEquiv.eval._proof_1 q4 q4 q35 i) _ q42 :); have q44 := (Transfer.tr_eq _ _ (HEquiv.eval q35 i) _ _ _ q43 q10 :); have q47 := (fun (q45 : ShelfModel.Sample) => q0 (q2 (q5.run (q8.run q45))) (q6
                                         (q8.run q45)) (q9 q45) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q49 :) :); (Transfer.discharge _ _ _ _ _ q3 q51 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
                                       exact Transfer.doneClose _ _ q54); clear i j p; intro capture i j); simp
  have h := u.swing_pane p i
  rw [e] at h
  unfold swapMat
  exact h

theorem send_gate_pane (g : Gate) (i : u.h.I) :
    u.send (Op.gate g) * u.pane i = u.pane (u.h.move (std g) i) * u.send (Op.gate g) := by
  rw [u.send_gate_swing, u.swing_pane]

theorem send_pure_pane {A : u.d.R} (h : A.Pure) (i : u.h.I) :
    u.send A * u.pane i = u.pane i * u.send A := by
  rw [u.send_pure h]
  (suffices q0 : ∀ (capture : Type), ∀ (x6 : Type), ∀ (x7 : Finite (capture × x6)), ∀ {x8 : Matrix x6 x6 (MonoidAlgebra u.d.K Gate)}, ∀ (x9 : capture), @Eq (Matrix (capture × x6) (capture × x6) (field u.d).K) (@HMul.hMul (Matrix
     (capture × x6) (capture × x6) (field u.d).K) (Matrix (capture × x6) (capture × x6) (field u.d).K) (Matrix (capture × x6) (capture × x6) (field u.d).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x6) (capture × x6)
     (capture × x6) ((field u.d).K) (@Fintype.ofFinite (capture × x6) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, capture × x6⟩, capture × x6⟩, field u.d⟩, capture × x6⟩, x7⟩)
     (@DFunLike.coe ((capture × x6 → capture × x6 → (field u.d).K) ≃ Matrix (capture × x6) (capture × x6) (field u.d).K) (capture × x6 → capture × x6 → (field u.d).K) (fun x => Matrix (capture × x6) (capture × x6) (field u.d).K) _ Matrix.of
     (fun (x10 : capture × x6) => fun (j : capture × x6) => @ite ((field u.d).K) (x10.1 = j.1) _ (@Matrix.map x6 x6 (MonoidAlgebra u.d.K Gate) u.d.K x8 (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x =>
     u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) x10.2 j.2) 0))) (@Matrix.diagonal (capture × x6) ((field u.d).K) (fun a b => propDecidable (a = b))
     (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))))) (fun (x10 : capture × x6) => @ite ((field u.d).K) ((fun i => (fun j => j = x9) i.1) x10) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K)
     ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@DFunLike.coe ((capture × x6 → capture × x6 → (field u.d).K) ≃ Matrix (capture × x6) (capture × x6)
     (field u.d).K) (capture × x6 → capture × x6 → (field u.d).K) (fun x => Matrix (capture × x6) (capture × x6) (field u.d).K) _ Matrix.of (fun (x10 : capture × x6) => fun (j : capture × x6) => @ite ((field u.d).K) (x10.1 = j.1) _
     (@Matrix.map x6 x6 (MonoidAlgebra u.d.K Gate) u.d.K x8 (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) x10.2 j.2) 0)) (@Matrix.diagonal (capture × x6) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x10 : capture × x6) => @ite
     ((field u.d).K) ((fun i => (fun j => j = x9) i.1) x10) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0)
     (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
     ((field u.d).K) ((field u.d).field))))))))))) (@HMul.hMul (Matrix (capture × x6) (capture × x6) (field u.d).K) (Matrix (capture × x6) (capture × x6) (field u.d).K) (Matrix (capture × x6) (capture × x6) (field u.d).K)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × x6) (capture × x6) (capture × x6) ((field u.d).K) (@Fintype.ofFinite (capture × x6) (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, capture × x6⟩, capture × x6⟩, field u.d⟩, capture × x6⟩, x7⟩)
     (@Matrix.diagonal (capture × x6) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (x10 : capture × x6) => @ite ((field u.d).K) ((fun i => (fun j => j = x9) i.1) x10) _ (@OfNat.ofNat ((field u.d).K)
     (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))))) (@DFunLike.coe
     ((capture × x6 → capture × x6 → (field u.d).K) ≃ Matrix (capture × x6) (capture × x6) (field u.d).K) (capture × x6 → capture × x6 → (field u.d).K) (fun x => Matrix (capture × x6) (capture × x6) (field u.d).K) _ Matrix.of (fun
     (x10 : capture × x6) => fun (j : capture × x6) => @ite ((field u.d).K) (x10.1 = j.1) _ (@Matrix.map x6 x6 (MonoidAlgebra u.d.K Gate) u.d.K x8 (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x =>
     u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) x10.2 j.2) 0))))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring
     ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Matrix.diagonal (capture × x6) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero
     ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun
     (x10 : capture × x6) => @ite ((field u.d).K) ((fun i => (fun j => j = x9) i.1) x10) _ (@OfNat.ofNat ((field u.d).K) (nat_lit 1) (@One.toOfNat1 ((field u.d).K) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))) (@OfNat.ofNat
     ((field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))) (@DFunLike.coe ((capture × x6 → capture × x6 → (field u.d).K) ≃ Matrix (capture × x6) (capture × x6) (field u.d).K) (capture × x6 → capture × x6 → (field u.d).K)
     (fun x => Matrix (capture × x6) (capture × x6) (field u.d).K) _ Matrix.of (fun (x10 : capture × x6) => fun (j : capture × x6) => @ite ((field u.d).K) (x10.1 = j.1) _ (@Matrix.map x6 x6 (MonoidAlgebra u.d.K Gate) u.d.K x8 (fun
     (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) x10.2 j.2) 0))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q7 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx u.d.S u.d.idx)
      let q8 := (params u).L
      let q22 := opObj u.d.S u.d.K Gate
      let q26 := (params u).k
      let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I
      let q28 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q27 u.d.S
      let q29 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q22 q28 A
      have q58 := fun (q30 : ShelfModel.Stage) => have q56 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 u.d.S q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q31
        (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra u.d.K Gate)) _ _ q34 :); have q55 := (fun (q36 : Reidx q30) (q37 : (i : ShelfModel.Sample) → Matrix (q31 (q36.run i)) (q31 (q36.run i)) (MonoidAlgebra u.d.K Gate)) (q38 : Rep q36.stage A q37) =>
        have q49 := (@Transfer.tr_std q36.stage StationField (field u.d) :); have q53 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q36.stage u.h.I q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q39
        (@Transfer.Prog.models_empty q36.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q31 (q36.run i)) q41 (Rep.reidx q32 q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) q22 _ A _ q37 q42 q38 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q39 (@Transfer.Prog.models_empty q36.stage) q40 :); have q45 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ (fun i => q31 (q36.run i)) q44 (Rep.reidx q32 q36) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _
        (fun i => q39 i × q31 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q39 i × q31 (q36.run i)) q47 q46 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q26 _ (fun i => field u.d) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q50 :);
        have q52 := (@Transfer.Prog.fits q36.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ => DFunLike.coe Matrix.of
        fun i j => if i.1 = j.1 then Matrix.map ρ.2 (fun a => DFunLike.coe a.coeff 1) i.2 j.2 else 0) q29 (Params.mat (params u)) (fun i => ⟨⟨⟨PUnit.unit, q39 i⟩, q31 (q36.run i)⟩, q37 i⟩) q43 q51 :);
        (Transfer.doneBase q36.stage _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage (Type 1) Type) q53 :) :); (Transfer.discharge _ _ q22 _ _ q35 q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q56 :)
      have q59 := Transfer.doneClose _ _ q58
      let q60 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) => Matrix
        (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra u.d.K Gate)) => DFunLike.coe Matrix.of fun (i j : ρ.1.1.2 × ρ.1.2) =>
        if i.1 = j.1 then Matrix.map ρ.2 (fun (a : MonoidAlgebra u.d.K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) i.2 j.2 else OfNat.ofNat (nat_lit 0)) q29 (Params.mat (params u)) q59
      have q61 := @NF.instHMulElMatOfHFinite._proof_2 q26 q8 _ q8 q7 q60 (pane u i)
      let q74 := NF.mat q26 q8 q8
      let q76 := IPred u.h.I
      let q77 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) u.h.I q27 i
      have q93 := fun (q78 : ShelfModel.Stage) => have q91 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q78 u.h.I q79) => have q90 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → q79 (q81.run i))
        (q83 : Rep q81.stage i q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) u.h.I _ i _ q82 q84 q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q86 (@Transfer.tr_std q81.stage Type Prop) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :);
        have q89 := (@Transfer.Prog.fits q81.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q77 q76 (fun i => ⟨⟨PUnit.unit, q79 (q81.run i)⟩, q82 i⟩) q85 q88 :);
        (Transfer.doneBase q81.stage _ q89 :) :); (Transfer.discharge _ _ _ _ _ q80 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) Type) q91 :)
      have q94 := Transfer.doneClose _ _ q93
      let q95 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ j => j = ρ.2) q77 q76 q94
      let q96 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) q76 q28 q95
      let q97 := IPred q8
      have q124 := fun (q98 : ShelfModel.Stage) => have q122 := (fun (q99 : ShelfModel.Sample → Type) (q100 : Rep q98 u.h.I q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q99
        (@Transfer.Prog.models_empty q98) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q101 (@Transfer.tr_std q98 Type Prop) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q102 :); have q121 := (fun (q104 : Reidx q98) (q105 : (i : ShelfModel.Sample) → q99 (q104.run i) → Prop) (q106 : Rep q104.stage q95 q105) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _
        (fun i => q99 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q100 q104) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q99 (q104.run i))
        (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q100 q104) :); have q119 := (fun (q107 : ShelfModel.Sample → Type) (q108 : Rep q104.stage u.d.S q107) => have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ q107 q109 q108 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q76 _ q95 _ q105 q110 q106 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q107 q112 q108 :);
        have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q99 (q104.run i) × q107 i)
        (@Transfer.Prog.models_empty q104.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q115 (@Transfer.tr_std q104.stage Type Prop) :);
        have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q118 := (@Transfer.Prog.fits q104.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i =>
        ρ.2 i.1) q96 q97 (fun i => ⟨⟨⟨PUnit.unit, q99 (q104.run i)⟩, q107 i⟩, q105 i⟩) q111 q117 :); (Transfer.doneBase q104.stage _ q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104.stage (Type 1) Type) q119 :) :);
        (Transfer.discharge _ _ q76 _ _ q103 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) Type) q122 :)
      have q125 := Transfer.doneClose _ _ q124
      let q126 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 × ρ.1.2 → Prop) (fun ρ i => ρ.2 i.1) q96 q97 q125
      have q135 := @NF.instHMulElMatOfHFinite._proof_2 q26 q8 _ q8 q7 (pane u i) q60
      have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q147 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q12 :);
        have q145 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q14.run i) × q5 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q6 q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run i)) q16 (Rep.reidx q6 q14) :); have q18 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra u.d.K Gate)) _ _ q17 :); have q144 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q5 (q14.run (q19.run i))) (q5 (q14.run (q19.run i))) (MonoidAlgebra u.d.K Gate))
        (q21 : Rep q19.stage A q20) => have q142 := (fun (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q14.run (q19.run (q23.run i)))) (q25 : Rep q23.stage i q24) => have q63 := (fun (q62 : ShelfModel.Sample) => q15 (q19.run
        (q23.run q62)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q19.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q19) q23) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run (q19.run (q23.run i)))) q64 (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q19) q23) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))) q67 q66 :); have q69 := (@Transfer.tr_std q23.stage StationField (field u.d) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q26 _ (fun i => field u.d) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q14.run (q19.run
        (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))) q70 q66 :); have q72 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q8) q26) q8) q7 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run
        (q23.run i)))⟩, q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))⟩, field u.d⟩, q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))⟩) q63 q71 :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ q59 _ (@Transfer.Prog.models_push _ _ _ q22 q28 A _ _ (@Transfer.Prog.models_push _ _ _ q4 q27 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q19) q23)) (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q19) q23)) (@Rep.reidx _ q22 _ A q20 q21 q23)) :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q74 _ q60 _ (fun i => DFunLike.coe Matrix.of fun i_1 j => if i_1.1 = j.1 then Matrix.map (q20 (q23.run i)) (fun a => DFunLike.coe a.coeff 1) i_1.2 j.2 else 0) q72 q73 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q14.run (q19.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q19) q23) :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q14.run (q19.run (q23.run i)))) q127 (Rep.reidx (Rep.reidx (Rep.reidx q6 q14) q19) q23) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ q94 _
        (@Transfer.Prog.models_push _ _ _ _ q27 i _ q24 q127 q25) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q76 _ q95 _ (fun i j => j = q24 i) q128 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q26 _ (fun i => field u.d) q67 q69 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q97 _ q126 _ (fun i i_1 => i_1.1 = q24 i) q131
        (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q130) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.panelMask._proof_1 q26 q8 q126) _ q132 :); have q134 := (@Transfer.Prog.models_push q23.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q74
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q74 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q8) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) q4 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q8) q8) q26) q8) q7) q60) (pane u i) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))⟩, q2
        (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))⟩, field u.d⟩, q2 (q14.run (q19.run (q23.run i))) × q5 (q14.run (q19.run (q23.run i)))⟩, q15 (q19.run (q23.run i))⟩, DFunLike.coe Matrix.of fun i_1 j =>
        if i_1.1 = j.1 then Matrix.map (q20 (q23.run i)) (fun a => DFunLike.coe a.coeff 1) i_1.2 j.2 else 0⟩) (fun (x69 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q14.run (q19.run (q23.run x69))) × q5 (q14.run (q19.run (q23.run x69))))
        ((field u.d).K) (fun a b => propDecidable (a = b)) _ (fun i => if i.1 = q24 x69 then 1 else 0)) q75 q133 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ q135 _ (@Transfer.Prog.models_push _ _ _ q74 _ q60 _ _
        (@Transfer.Prog.models_push _ _ _ q74 _ _ _ _ q72 q133) q73) :); have q137 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q134) q136 :); have q140 := (fun (q138 : ShelfModel.Sample) => @q0 _ _ (q15 (q19.run
        (q23.run q138))) (q20 (q23.run q138)) (q24 q138) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q137 q140) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q14) q19) q142 :) :);
        (Transfer.discharge _ _ q22 _ _ q18 q144 :) :); (Transfer.dischargeProof _ _ _ (id q7) _ (Transfer.tr_fact (IsHFinite q8) _ q13) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q147 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q149 :)
      exact Transfer.doneClose _ _ q151); clear A h i; intro capture capture capture A i)
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases e : a = b <;> simp [e]

end OAI.NumberTheory.ShaFiniteness.Init.Setup
