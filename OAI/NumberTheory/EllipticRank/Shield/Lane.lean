-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.API
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Density

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

structure Thin {plain : Bool} (z : Plates plain) : Prop where
  mod : z.G.Mod (hlog (hcard z.L))
  test : Testable z.L

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev Y (s : Slot) (m : Mode) := z.Y s t.p m
abbrev vv (s : Slot) (m : Mode) (A : z.mat) : (t.Y s m).End := z.verY s t.p m m A

abbrev lane (s : Slot) (m : Mode) (A : zMat z.L) : (t.Y s m).End :=
  t.vv s m (z.front A)

abbrev proj (s : Slot) (m : Mode) (c : Swatch z.L) := t.lane s m (zMask c)

lemma legal_y : Legal t.Y := by unfold Y; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                  (plot_id J_1)))) (legal_auto t.p J_1)) a_1
lemma legal_vv : Legal t.vv := by unfold vv; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_verY z J_2) (Plot.app
                                    (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto t.p J_2)) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                    (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2
lemma legal_lane : Legal t.lane := by unfold lane; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (legal_vv t J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                        (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.map ρ.2 ⇑(Int.castRingHom ρ.1.2.K)) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty z.toSettings.12) z.toAmbient.1) J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 ℤ) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty z.toSettings.12) J_2) a_2))))
lemma legal_proj : Legal t.proj := by unfold proj; (rename_i p4_1; exact fun I => plot_fun (α := fun i => Slot) (β := fun i x => (m : Mode) → NSA.Obj.El (Swatch z.L) → Obj.End (@Y _ _ p4_1 t x m)) fun J r x a => plot_fun (α := fun i =>
                                                      Mode) (β := fun i x_1 => NSA.Obj.El (Swatch z.L) → Obj.End (@Y _ _ p4_1 t (x i) x_1)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => NSA.Obj.El (Swatch z.L)) (β := fun i x_2 => Obj.End
                                                      (@Y _ _ p4_1 t (x (ieval r i)) (x_1 i))) fun J_2 r_1 x_2 a_2 => Plot.app (α := fun i => NSA.Obj.El (zMat z.L)) (β := fun i x_3 => Obj.End (@Y _ _ p4_1 t (x (ieval r (ieval r_1 i))) (x_1
                                                      (ieval r_1 i)))) (Plot.app (α := fun i => Mode) (β := fun i x_3 => NSA.Obj.El (zMat z.L) → Obj.End (@Y _ _ p4_1 t (x (ieval r (ieval r_1 i))) x_3)) (Plot.app (α := fun i => Slot)
                                                      (β := fun i x => (m : Mode) → NSA.Obj.El (zMat z.L) → Obj.End (@Y _ _ p4_1 t x m)) (@legal_lane _ _ p4_1 t J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Slot)
                                                      (Plot.asLegal (α := fun i => Slot) a J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2)
                                                      (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Mode) (Plot.asLegal (α := fun i =>
                                                      Mode) a_1 J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2)))) (x := fun i => @zMask _ p4_1 (x_2 i))
                                                      (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ => @Matrix.diagonal _ _ ρ.1.2 _ fun s =>
  if ρ.2 s = true then 1 else 0) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj z.L)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty z.L) (idxDec (self := p4_1))) J_2) a_2)))

section
variable (z)
open Classical

omit [HIdx z.L] in
lemma front_zero : z.front 0 = 0 := by
  (suffices q0 : ∀ (capture : Type), ∀ (x4 : StationField), @Eq (Matrix capture capture x4.K) (Matrix.map 0 (DFunLike.coe (Int.castRingHom x4.K))) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toParams
      let q5 := q4.L
      let q8 := q4.k
      let q9 := Params.squareInt q4 0
      have q10 := @HMatrix.instZeroEl._proof_1 q5 q5 ℤ instMulZeroClassOfSemiring.toZero
      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ q10 _ (@Transfer.Prog.models_push q1 _ _ _ _ q5 _ q2
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat q5) _ 0 _ (fun i => 0) q12 q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.squareInt._proof_1 q4 0) _ q13 :); have q23 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q8 q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q6 q12 q7 :);
        have q16 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (Params.intSquare q4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q9 (fun i => ⟨⟨PUnit.unit, q2 i⟩, q6 i⟩) (fun i => 0) q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.fromInt._proof_1 q4 q9) _ q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q8 q5 q5) _ (@Transfer.Prog.models_push q1 _ _ _ _ q8 _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ q5 _ q2
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3) q3) q7) :); have q19 := (Transfer.tr_eq _ _ (Params.front q4 0) _ _ _ q17 q18 :); have q21 := (fun (q20 : ShelfModel.Sample) => q0
        (q2 q20) (q6 q20) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q19 q21) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
      exact Transfer.doneClose _ _ q27); intro capture capture); simp

omit [HIdx z.L] in
lemma front_add (A B : zMat z.L) : z.front (A+B) = z.front A + z.front B := by
  (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (A B : Matrix capture capture ℤ), Matrix.map (A + B) (DFunLike.coe (Int.castRingHom capture_1.K)) = Matrix.map A (DFunLike.coe (Int.castRingHom capture_1.K)) + Matrix.map B
     (DFunLike.coe (Int.castRingHom capture_1.K)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toParams
      let q5 := q4.L
      let q8 := q4.k
      let q15 := zMat q5
      let q22 := Params.squareInt q4 (A + B)
      have q25 := @HMatrix.instAddEl._proof_1 q5 q5 ℤ Int.instAdd A B
      let q28 := HMatrix q5 q5 ℤ
      let q33 := Params.intSquare q4
      let q36 := Params.front q4 A
      let q37 := Params.front q4 B
      let q38 := Params.squareInt q4 A
      let q42 := NF.mat q8 q5 q5
      let q45 := Params.squareInt q4 B
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q10 :);
        have q58 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q8 q6) => have q57 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q2 (q12.run i)) ℤ) (q14 : Rep q12.stage A q13) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ _ q2 q3 q12) :); have q17 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q12.run i)) q16 (@Rep.reidx q1 _ _ _ q2 q3 q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q17 :); have q56 := (fun
        (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run (q19.run i))) (q2 (q12.run (q19.run i))) ℤ) (q21 : Rep q19.stage B q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q12) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q4.k _ (fun i => q6 (q12.run (q19.run i))) q23 (Rep.reidx (@Rep.reidx q1 _ _ _ q6 q7 q12) q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
        (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q12) q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
        (fun i => q2 (q12.run (q19.run i))) q26 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q12) q19) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) q28 _ A _ (fun i => q13 (q19.run i)) q27
        (@Rep.reidx _ q15 _ A q13 q14 q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℤ) q28 _ B _ q20 q29 q21 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) q15 _ (A + B) _
        (fun i => q13 (q19.run i) + q20 i) q23 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q30) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q4 (A + B)) _ q31 :); have q34 := (@Transfer.Prog.models_push q19.stage
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) q33 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q22 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q6 (q12.run (q19.run i))⟩) (fun i => q13 (q19.run i) + q20 i) q24 q32 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.fromInt._proof_1 q4 q22) _ q34 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q4 A) _ (@Transfer.Prog.models_push _ _ _ q15 _ A _ _ q23 (@Rep.reidx _ q15 _ A q13 q14 q19)) :);
        have q40 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) q33 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q38 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q6 (q12.run (q19.run i))⟩) (fun i => q13 (q19.run i)) q24 q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q4 q38) _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => q6 (q12.run (q19.run i))) q27 (Rep.reidx
        (@Rep.reidx q1 _ _ _ q6 q7 q12) q19) :); have q44 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q42 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q8) q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q2 (q12.run (q19.run i))⟩, q6 (q12.run (q19.run i))⟩) (fun i => Matrix.map (q13 (q19.run i)) (DFunLike.coe
        (Int.castRingHom (q6 (q12.run (q19.run i))).K))) q43 q41 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q4 B) _ (@Transfer.Prog.models_push _ _ _ q15 _ B _ q20 q23 q21) :);
        have q47 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) q33 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q45 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q6 (q12.run (q19.run i))⟩) (fun i => q20 i) q24 q46 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q4 q45) _ q47 :); have q49 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K)
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q42 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q42 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q8) q36) q37 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q2 (q12.run (q19.run i))⟩, q6 (q12.run (q19.run i))⟩, Matrix.map (q13 (q19.run i)) (DFunLike.coe
        (Int.castRingHom (q6 (q12.run (q19.run i))).K))⟩) (fun i => Matrix.map (q20 i) (DFunLike.coe (Int.castRingHom (q6 (q12.run (q19.run i))).K))) q44 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instAddElMat._proof_1 q8 q5 q5 q36 q37) _ q49 :); have q51 := (Transfer.tr_eq _ _ (Params.front q4 (A + B)) _ _ _ q35 q50 :); have q54 := (fun (q52 : ShelfModel.Sample) => q0 (q2 (q12.run (q19.run q52))) (q6 (q12.run
        (q19.run q52))) (q13 (q19.run q52)) (q20 q52) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q51 q54) :) :); (Transfer.discharge _ _ q15 _ _ q18 q56 :) :); (Transfer.discharge _ _ q15 _ _ q11 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); clear A B; intro capture capture A B); ext; simp

lemma front_one : z.front 1 = 1 := by
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : StationField), ∀ (x6 : DecidableEq capture), @Eq (Matrix capture capture x5.K) (Matrix.map 1 (DFunLike.coe (Int.castRingHom x5.K))) (@OfNat.ofNat (Matrix capture capture x5.K) (nat_lit 1)
     (@One.toOfNat1 (Matrix capture capture x5.K) (@Matrix.one capture x5.K (fun a b => propDecidable (a = b)) _ _))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := z.toParams
      let q5 := q4.L
      let q11 := Params.squareInt q4 1
      have q12 := @HMatrix.instOneElOfZero._proof_1 q5 ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q28 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q4.k q6) => have q26 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run i))) (q10 : Rep q8.stage (I := DecEqObj q5) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run i))) idxDec q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2)
        (DecEqObj q5) _ idxDec _ q9 q13 q10 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat q5) _ 1 _ (fun i => 1) q15 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q14) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.squareInt._proof_1 q4 1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q6 (q8.run i)) q15 (@Rep.reidx q1 _ _ _ q6 q7 q8) :);
        have q19 := (@Transfer.Prog.models_push q8.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (Params.intSquare q4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField)
        (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q4.k) q11 (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q6 (q8.run i)⟩) (fun i => 1) q18 q17 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q4 q11) _ q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q4.k q5) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13
        (@Rep.reidx q1 _ _ _ q6 q7 q8)) :); have q22 := (Transfer.tr_eq _ _ (Params.front q4 1) _ _ _ q20 q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q2 (q8.run q23)) (q6 (q8.run q23)) (q9 q23) :);
        (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q22 q24) :) :); (Transfer.discharge _ _ (DecEqObj q5) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3)) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
      exact Transfer.doneClose _ _ q32); intro capture capture capture); ext; simp [Matrix.one_apply]

lemma front_mul (A B : zMat z.L) : z.front (A*B) = z.front A * z.front B := by
  (suffices q0 : ∀ (capture : Type), ∀ (x7 : StationField), ∀ (x8 : Fintype capture), ∀ (x9 : Matrix capture capture ℤ), ∀ (x10 : Matrix capture capture ℤ), ∀ (x11 : Finite capture), @Eq (Matrix capture capture x7.K)
     (@Matrix.map capture capture ℤ x7.K (@HMul.hMul (Matrix capture capture ℤ) (Matrix capture capture ℤ) (Matrix capture capture ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x9 x10) (DFunLike.coe (Int.castRingHom x7.K))) (@HMul.hMul (Matrix capture capture x7.K)
     (Matrix capture capture x7.K) (Matrix capture capture x7.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x7.K (@Fintype.ofFinite capture (NF.instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x7⟩, capture⟩, x11⟩, Matrix.map x9 (DFunLike.coe (Int.castRingHom x7.K))⟩, Matrix.map x10 (DFunLike.coe (Int.castRingHom x7.K))⟩)) _ _) (Matrix.map x9 (DFunLike.coe (Int.castRingHom x7.K)))
     (Matrix.map x10 (DFunLike.coe (Int.castRingHom x7.K)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := z.toParams
      let q5 := q4.L
      let q8 := q4.k
      let q12 := FintObj q5
      let q19 := zMat q5
      let q30 := HMatrix q5 q5 ℤ
      let q31 := Params.squareInt q4 (A * B)
      have q36 := @HMatrix.mul._proof_1 q5 q5 q5 ℤ Int.instSemiring qi1 A B
      let q46 := Params.intSquare q4
      let q49 := Params.front q4 A
      let q50 := Params.front q4 B
      have q51 := @NF.instHMulElMatOfHFinite._proof_2 q8 q5 _ q5 (Settings.finite q4.toSettings) q49 q50
      let q52 := Params.squareInt q4 A
      let q56 := NF.mat q8 q5 q5
      have q58 := Settings.finite q4.toSettings
      let q60 := Params.squareInt q4 B
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q76 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q8 q6) => have q74 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → Fintype (q2 (q9.run i))) (q11 : Rep q9.stage (I := q12) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q9.run i))) idxFin q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i =>
        q2 (q9.run i)) q13 (@Rep.reidx q1 _ _ _ q2 q3 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q14 :); have q73 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q9.run
        (q16.run i))) (q2 (q9.run (q16.run i))) ℤ) (q18 : Rep q16.stage A q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run (q16.run i)))
        (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q9) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run (q16.run i))) q20
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q9) q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q21 :); have q72 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q2
        (q9.run (q16.run (q23.run i)))) (q2 (q9.run (q16.run (q23.run i)))) ℤ) (q25 : Rep q23.stage B q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run (q16.run
        (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q9) q16) q23) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q26 :);
        have q70 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), Finite (q2 (q9.run (q16.run (q23.run (q28.run i)))))) => have q32 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q9) q16) q23) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q2 (q9.run (q16.run (q23.run (q28.run i)))))
        (@Transfer.Prog.models_empty q28.stage) q32 :); have q34 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q6 q7 q9) q16) q23) q28 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q4.k _ (fun i => q6 (q9.run (q16.run (q23.run (q28.run i))))) q33 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run (q16.run (q23.run
        (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q32 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run (q16.run (q23.run (q28.run i))))) q37 q32 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q9.run (q16.run (q23.run (q28.run i))))) q38 q32 :); have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q16) q23) q28 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q12 _ idxFin _ (fun i => q10 (q16.run (q23.run (q28.run i)))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q30 _ A _
        (fun i => q17 (q23.run (q28.run i))) q41 (@Rep.reidx _ q19 _ A _ (@Rep.reidx _ q19 _ A q17 q18 q23) q28) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q30 _ B _ (fun i => q24 (q28.run i)) q42
        (@Rep.reidx _ q19 _ B q24 q25 q28) :); have q44 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q5) (A * B) (fun i => ⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩) (fun i => q17 (q23.run (q28.run i)) * q24 (q28.run i)) q33
        (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q43) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q4 (A * B)) _ q44 :); have q47 := (@Transfer.Prog.models_push q28.stage
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q31 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q6 (q9.run (q16.run (q23.run (q28.run i))))⟩) (fun i => q17 (q23.run (q28.run i)) * q24
        (q28.run i)) q35 q45 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q4 q31) _ q47 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q4 A) _
        (@Transfer.Prog.models_push _ _ _ q19 _ A _ _ q33 (@Rep.reidx _ q19 _ A _ (@Rep.reidx _ q19 _ A q17 q18 q23) q28)) :); have q54 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ℤ) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q52 (fun i =>
        ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q6 (q9.run (q16.run (q23.run (q28.run i))))⟩) (fun i => q17 (q23.run (q28.run i))) q35 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.fromInt._proof_1 q4 q52) _ q54 :); have q57 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q8) q5) (Settings.finite q4.toSettings) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q6 (q9.run (q16.run (q23.run (q28.run i))))⟩, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩) q29
        (@Transfer.Prog.models_push _ _ _ _ _ q5 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q8 _ _ q38 q34) q32) :); have q59 := (@Transfer.Prog.models_push q28.stage
        ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q56 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) (HFinite q5) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q8) q5) q58) q49 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q6 (q9.run (q16.run (q23.run
        (q28.run i))))⟩, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q29 i⟩) (fun i => Matrix.map (q17 (q23.run (q28.run i))) (DFunLike.coe (Int.castRingHom (q6 (q9.run (q16.run (q23.run (q28.run i))))).K))) q57 q55 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q4 B) _ (@Transfer.Prog.models_push _ _ _ q19 _ B _ _ q33 (@Rep.reidx _ q19 _ B q24 q25 q28)) :); have q62 := (@Transfer.Prog.models_push q28.stage
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q5) q8) q60 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q6 (q9.run (q16.run (q23.run (q28.run i))))⟩) (fun i => q24 (q28.run i)) q35 q61 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q4 q60) _ q62 :); have q64 := (@Transfer.Prog.models_push q28.stage
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q56
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q56 (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) =>
        Finite ρ.1.1.2) (HFinite q5) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q8) q5) q58) q49) q50 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run
        (q28.run i))))⟩, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q6 (q9.run (q16.run (q23.run (q28.run i))))⟩, q2 (q9.run (q16.run (q23.run (q28.run i))))⟩, q29 i⟩, Matrix.map (q17 (q23.run (q28.run i))) (DFunLike.coe (Int.castRingHom
        (q6 (q9.run (q16.run (q23.run (q28.run i))))).K))⟩) (fun i => Matrix.map (q24 (q28.run i)) (DFunLike.coe (Int.castRingHom (q6 (q9.run (q16.run (q23.run (q28.run i))))).K))) q59 q63 :); have q65 := (Transfer.tr_eq _ _
        (Params.front q4 (A * B)) _ _ _ q48 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q64) :); have q68 := (fun (q66 : ShelfModel.Sample) => q0 _ (q6 (q9.run (q16.run (q23.run (q28.run q66))))) (q10 (q16.run (q23.run (q28.run q66)))) (q17
        (q23.run (q28.run q66))) (q24 (q28.run q66)) (q29 q66) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.dischargeProof _ _ _ (id (Settings.finite q4.toSettings)) _ (Transfer.tr_fact
        (IsHFinite q5) _ q27) q70 :) :); (Transfer.discharge _ _ q19 _ _ q22 q72 :) :); (Transfer.discharge _ _ q19 _ _ q15 q73 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); clear A B; intro capture capture capture A B capture); ext; simp [Matrix.mul_apply]; congr!

end

variable [Pages z] {s : Slot} {m : Mode} (hs : z.Live s) (hm : z.Valid m)

lemma flies (s : Slot) (m : Mode) (A : zMat z.L) :
    z.FliesV s t.p m m (z.front A) := (z.ok_fromInt _).flies ..

include hs hm

lemma lane_zero : t.lane s m 0 = 0 := by
  rw [lane, vv, front_zero, z.verY_zero hs t.has hm hm]

lemma lane_add (A B : zMat z.L) :
    t.lane s m (A+B) = t.lane s m A + t.lane s m B := by
  rw [lane, front_add]
  exact z.verY_add hs t.has hm hm (t.flies ..) (t.flies ..)

lemma lane_one : t.lane s m 1 = 1 := by
  rw [lane, front_one]
  exact z.verY_one hs t.has hm

lemma lane_mul (A B : zMat z.L) :
    t.lane s m (A*B) = (t.lane s m A).comp (t.lane s m B) := by
  rw [lane, front_mul]
  exact z.verY_mul hs t.has hm hm hm (t.flies ..) (t.flies ..)

open Classical

set_option maxHeartbeats 20000000 in
def board (hs : z.Live s) (hm : z.Valid m) : Board z.L (t.Y s m) where
  seat := t.lane s m
  mount A B := ⟨t.lane s m (if A * B = 1 ∧ B * A = 1 then A else 1), by
    split
    · rename_i h
      exact Hom.bijective_of_inverse (t.lane s m B)
        (fun x => by rw [← Hom.comp_apply, ← t.lane_mul hs hm, h.2, t.lane_one hs hm]; simp)
        (fun x => by rw [← Hom.comp_apply, ← t.lane_mul hs hm, h.1, t.lane_one hs hm]; simp)
    · rw [t.lane_one hs hm]
      exact (1 : (t.Y s m).Aut).bijective⟩
  seat_legal := by exact fun I => Plot.app (Plot.app (legal_lane t I) (legal_auto s I)) (legal_auto m I)
  mount_legal := by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _ _
                     let q5 := z.toSettings
                     let q6 := q5.L
                     let q7 := zMat q6
                     let q13 := Chassis.H z.toChassis
                     let q15 := Y t s m
                     have q24 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)))
                     have q45 := @congrArg _ Prop _ _ (fun _a => Hom.Bijective _a) (@lane_one _ _ _ t qi2 _ _ hs hm)
                     have q46 := @Obj.Iso.bijective q5.G (Chassis.sigX z.toChassis) q13 q15 q15 1
                     have q113 := fun (q79 : NSA.Obj.El q7) (q80 : NSA.Obj.El q7) => have q84 := (fun (q81 : ¬(q79 * q80 = 1 ∧ q80 * q79 = 1)) => have q82 := (@if_neg _ instDecidableAnd q81 (NSA.Obj.El q7) q79 1 :);
                       have q83 := (@congrArg _ Prop _ _ Hom.Bijective (@congrArg _ (Obj.End q15) _ _ (lane t s m) q82) :); (Eq.mpr (id q83) (Eq.mpr (id q45) q46) :) :); have q91 := (Eq.symm (@lane_mul _ _ _ t qi2 _ _ hs hm q80 q79) :);
                       have q102 := (Eq.symm (@lane_mul _ _ _ t qi2 _ _ hs hm q79 q80) :); have q111 := (fun (q85 : q79 * q80 = 1 ∧ q80 * q79 = 1) => have q86 := (@if_pos _ instDecidableAnd q85 (NSA.Obj.El q7) q79 1 :);
                       have q87 := (@congrArg _ Prop _ _ Hom.Bijective (@congrArg _ (Obj.End q15) _ _ (lane t s m) q86) :); have q98 := (fun (q88 : HX.Obj.El q15 ⊤) => have q89 := (@Hom.comp_apply q5.G
                       (Chassis.sigX z.toChassis) q13 ⊤ q15 q15 q15 (lane t s m q80) (lane t s m q79) q88 :); have q90 := (@congrArg _ Prop _ _ (fun _a => _a = q88) (Eq.symm q89) :); have q92 := (@congrArg _ Prop _ _ (fun _a =>
                       Hom.apply _a q88 = q88) q91 :); have q93 := (@congrArg _ Prop _ _ (fun _a => Hom.apply (lane t s m _a) q88 = q88) (And.right q85) :); have q94 := (@congrArg _ Prop _ _ (fun _a => Hom.apply _a q88 = q88)
                       (@lane_one _ _ _ t qi2 _ _ hs hm) :); have q95 := (@congrArg _ (HX.Obj.El q15 ⊤ → Prop) _ _ Eq (@Hom.one_apply _ _ q13 _ q15 q88) :); have q96 := (Eq.trans (congrFun' q95 q88) (@eq_self (HX.Obj.El q15 ⊤) q88) :);
                       have q97 := (Eq.mpr (id q93) (Eq.mpr (id q94) (of_eq_true q96)) :); (Eq.mpr (id q90) (Eq.mpr (id q92) q97) :) :); have q109 := (fun (q99 : HX.Obj.El q15 ⊤) => have q100 := (@Hom.comp_apply q5.G
                       (Chassis.sigX z.toChassis) q13 ⊤ q15 q15 q15 (lane t s m q79) (lane t s m q80) q99 :); have q101 := (@congrArg _ Prop _ _ (fun _a => _a = q99) (Eq.symm q100) :); have q103 := (@congrArg _ Prop _ _ (fun _a =>
                       Hom.apply _a q99 = q99) q102 :); have q104 := (@congrArg _ Prop _ _ (fun _a => Hom.apply (lane t s m _a) q99 = q99) (And.left q85) :); have q105 := (@congrArg _ Prop _ _ (fun _a => Hom.apply _a q99 = q99)
                       (@lane_one _ _ _ t qi2 _ _ hs hm) :); have q106 := (@congrArg _ (HX.Obj.El q15 ⊤ → Prop) _ _ Eq (@Hom.one_apply _ _ q13 _ q15 q99) :); have q107 := (Eq.trans (congrFun' q106 q99) (@eq_self (HX.Obj.El q15 ⊤) q99) :);
                       have q108 := (Eq.mpr (id q104) (Eq.mpr (id q105) (of_eq_true q107)) :); (Eq.mpr (id q101) (Eq.mpr (id q103) q108) :) :); (Eq.mpr (id q87) (Hom.bijective_of_inverse _ q98 q109) :) :);
                       (@Decidable.casesOn (q79 * q80 = 1 ∧ q80 * q79 = 1) (fun (x : Decidable (q79 * q80 = 1 ∧ q80 * q79 = 1)) => @Hom.Bijective q5.G (Chassis.sigX z.toChassis) q13 q15 q15 (@lane plain z _ t s m (@ite (NSA.Obj.El q7)
                          (q79 * q80 = 1 ∧ q80 * q79 = 1) instDecidableAnd q79 1))) instDecidableAnd q84 q111 :)
                     exact fun (q1 : Probe) => have q115 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q7) (q8 : Plot q4) => have q78 := (fun (q9 : Probe) (q10 : NSA.Obj.El
                       (Arr q9.obj q2.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El q7) (q12 : Plot q11) => have q14 := (@Obj.Iso.legal_mk q5.G (Chassis.sigX z.toChassis) q13 q9 :); have q16 := (@legal_auto _ _ _
                       (@Obj.instAllLegal _ _ q13) q15 q9 :); have q17 := (@legal_auto _ _ _ (instAllLegalEl (fixed Stamp)) s q9 :); have q18 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) m q9 :); have q19 := (Plot.app (Plot.app
                       (@legal_lane plain z qi1 t q9) q17) q18 :); have q20 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) (HMatrix q6 q6 ℤ) q9 :); have q23 := (fun (q21 : NSA.Obj.El q9.obj) =>
                       @HMatrix.mul._proof_1 q6 q6 q6 ℤ Int.instSemiring qi1 (q4 (ieval q10 q21)) (q11 q21) :); have q25 := (@legal_auto _ _ _ q24 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
                       Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q6) q6) idxFin) q9 :); have q26 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q9) (plot_id q9) :);
                       have q27 := (Transfer.Prog.plot_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q25 (Plot.app (Plot.asLegal q8 q9) q26) :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q27 q12 :);
                       have q29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q9) q20) (fun i => q4 (ieval q10 i) * q11 i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q28) :); have q30 := (Plot.app q29 (@legal_auto _ _ _
                       (instAllLegalEl q7) 1 q9) :); have q33 := (fun (q31 : NSA.Obj.El q9.obj) => @HMatrix.mul._proof_1 q6 q6 q6 ℤ Int.instSemiring qi1 (q11 q31) (q4 (ieval q10 q31)) :);
                       have q34 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 (@Transfer.Prog.plot_push q9 _ _ _ _ _ (@Transfer.Prog.plot_push q9 _ _ _ _ q11 q25 q12) (Plot.app (Plot.asLegal q8 q9) q26)) :);
                       have q35 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q9) q20) (fun i => q11 i * q4 (ieval q10 i)) q34 :); have q36 := (Plot.app q35 (@legal_auto _ _ _ (instAllLegalEl q7) 1 q9) :); have q37 := (plot_ite
                       (Plot.app (Plot.app (legal_and q9) q30) q36) (Plot.app (Plot.asLegal q8 q9) q26) (@legal_auto _ _ _ (instAllLegalEl q7) 1 q9) :); have q38 := (Plot.app (Plot.app (Plot.app q14 q16) q16) (Plot.app q19 q37) :);
                       have q76 : (∀ (q39 : NSA.Obj.El q9.obj), Hom.Bijective (lane t s m (if q4 (ieval q10 q39) * q11 q39 = 1 ∧ q11 q39 * q4 (ieval q10 q39) = 1 then q4 (ieval q10 q39) else 1))) := (fun (q39 : NSA.Obj.El q9.obj) =>
                       let q41 := (q4 (ieval q10 q39) * q11 q39 :); let q42 := (q11 q39 * q4 (ieval q10 q39) :); have q47 := (fun (q40 : ¬(q41 = 1 ∧ q42 = 1)) => have q43 := (@if_neg _ instDecidableAnd q40 (NSA.Obj.El q7) (q4
                       (ieval q10 q39)) 1 :); have q44 := (@congrArg _ Prop _ _ Hom.Bijective (@congrArg _ (Obj.End q15) _ _ (lane t s m) q43) :); (Eq.mpr (id q44) (Eq.mpr (id q45) q46) :) :); have q54 := (@lane_mul _ _ _ t qi2 _ _ hs hm
                       (q11 q39) (q4 (ieval q10 q39)) :); have q65 := (@lane_mul _ _ _ t qi2 _ _ hs hm (q4 (ieval q10 q39)) (q11 q39) :); have q74 := (fun (q48 : q41 = 1 ∧ q42 = 1) => have q49 := (@if_pos _ instDecidableAnd q48
                       (NSA.Obj.El q7) (q4 (ieval q10 q39)) 1 :); have q50 := (@congrArg _ Prop _ _ Hom.Bijective (@congrArg _ (Obj.End q15) _ _ (lane t s m) q49) :); have q61 := (fun (q51 : HX.Obj.El q15 ⊤) =>
                       have q52 := (@Hom.comp_apply q5.G (Chassis.sigX z.toChassis) q13 ⊤ q15 q15 q15 (lane t s m (q11 q39)) (lane t s m (q4 (ieval q10 q39))) q51 :); have q53 := (@congrArg _ Prop _ _ (fun _a => _a = q51) (Eq.symm q52) :);
                       have q55 := (@congrArg _ Prop _ _ (fun _a => Hom.apply _a q51 = q51) (Eq.symm q54) :); have q56 := (@congrArg _ Prop _ _ (fun _a => Hom.apply (lane t s m _a) q51 = q51) (And.right q48) :);
                       have q57 := (@congrArg _ Prop _ _ (fun _a => Hom.apply _a q51 = q51) (@lane_one _ _ _ t qi2 _ _ hs hm) :); have q58 := (@congrArg _ (HX.Obj.El q15 ⊤ → Prop) _ _ Eq (@Hom.one_apply _ _ q13 _ q15 q51) :);
                       have q59 := (Eq.trans (congrFun' q58 q51) (@eq_self (HX.Obj.El q15 ⊤) q51) :); have q60 := (Eq.mpr (id q56) (Eq.mpr (id q57) (of_eq_true q59)) :); (Eq.mpr (id q53) (Eq.mpr (id q55) q60) :) :); have q72 := (fun
                       (q62 : HX.Obj.El q15 ⊤) => have q63 := (@Hom.comp_apply q5.G (Chassis.sigX z.toChassis) q13 ⊤ q15 q15 q15 (lane t s m (q4 (ieval q10 q39))) (lane t s m (q11 q39)) q62 :); have q64 := (@congrArg _ Prop _ _ (fun _a =>
                       _a = q62) (Eq.symm q63) :); have q66 := (@congrArg _ Prop _ _ (fun _a => Hom.apply _a q62 = q62) (Eq.symm q65) :); have q67 := (@congrArg _ Prop _ _ (fun _a => Hom.apply (lane t s m _a) q62 = q62) (And.left q48) :);
                       have q68 := (@congrArg _ Prop _ _ (fun _a => Hom.apply _a q62 = q62) (@lane_one _ _ _ t qi2 _ _ hs hm) :); have q69 := (@congrArg _ (HX.Obj.El q15 ⊤ → Prop) _ _ Eq (@Hom.one_apply _ _ q13 _ q15 q62) :);
                       have q70 := (Eq.trans (congrFun' q69 q62) (@eq_self (HX.Obj.El q15 ⊤) q62) :); have q71 := (Eq.mpr (id q67) (Eq.mpr (id q68) (of_eq_true q70)) :); (Eq.mpr (id q64) (Eq.mpr (id q66) q71) :) :); (Eq.mpr (id q50)
                       (Hom.bijective_of_inverse _ q61 q72) :) :); (@Decidable.casesOn (q41 = 1 ∧ q42 = 1) (fun (x : Decidable (q41 = 1 ∧ q42 = 1)) => @Hom.Bijective q5.G (Chassis.sigX z.toChassis) q13 q15 q15 (@lane plain z _ t s m (@ite
                       (NSA.Obj.El q7) (q41 = 1 ∧ q42 = 1) instDecidableAnd (q4 (ieval q10 q39)) 1))) instDecidableAnd q47 q74 :) :); (@Plot.app _ _ _ _ _ _ _ _ q38 q76 (@plot_proof q9 _ q76) :) :); (@plot_fun q2 (fun i => NSA.Obj.El q7)
                       (fun i x => Obj.Iso q15 q15) (internalSpace Dyn) q13.zoneSpace (fun i => instLawElInternalSpaceDyn q7) (fun i x => Obj.Iso.instLawZoneSpace) (fun i B =>
                       { hom := lane t s m (if q4 i * B = 1 ∧ B * q4 i = 1 then q4 i else 1), bijective := q113 (q4 i) B }) q78 :) :);
                       (@plot_fun q1 (fun i => NSA.Obj.El q7) (fun i x => NSA.Obj.El q7 → Obj.Iso q15 q15) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace (Settings.G q5) (Chassis.sigX (@Sheets.toChassis plain
                          (@Plates.toSheets plain z))) q13)) (fun i => instLawElInternalSpaceDyn q7) (fun i x => instLawForallHom) (fun i A B => { hom := lane t s m (if A * B = 1 ∧ B * A = 1 then A else 1), bijective := q113 A B }) q115 :))

lemma covers : (t.board hs hm).Covers fun _ => True where
  cheap _ := trivial
  add _ _ := t.lane_add hs hm ..
  mul _ _ := t.lane_mul hs hm ..
  one := t.lane_one hs hm
  mount _ _ h k := by simp only [board, if_pos (And.intro h k)]

lemma proj_idem (c) : (t.proj s m c).comp (t.proj s m c) = t.proj s m c :=
  (t.covers hs hm).mask_idem c

lemma proj_rank (hz : Thin z) (c) :
    (t.proj s m c).rank = (t.Y s m).dim * z.G.res (density c) :=
  have := hz.test
  (t.covers hs hm).rank_mask hz.mod c

lemma proj_rank_comp (hz : Thin z) (f : (t.Y s m).End)
    (cross : ∀ A, (t.lane s m A).comp f = f.comp (t.lane s m A)) (c) :
    ((t.proj s m c).comp f).rank = f.rank * z.G.res (density c) := by
  have := hz.test
  rw [Hom.rank, (t.covers hs hm).pack_sub hz.mod
    (U := fun d => ((t.proj s m d).comp f).range) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_range J) (legal_auto (Y t s m) J)) (legal_auto (Y t s m) J)) (Plot.app (Plot.app (Plot.app (Plot.app
      (Plot.app (Hom.legal_comp J) (legal_auto (Y t s m) J)) (legal_auto (Y t s m) J)) (legal_auto (Y t s m) J)) (Plot.app (Plot.app (Plot.app (legal_proj t J) (legal_auto s J)) (legal_auto m J)) a))
      (legal_auto f J))) _ c, ← density_rexpect_mul]
  · apply congrArg
    funext i
    rw [← Hom.rank]
    obtain e|e : c i = std true ∨ c i = std false := by (suffices q0 : ∀ (capture : Type) (c : capture → Bool) (i : capture), c i = true ∨ c i = false from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            let q4 := z.L
                                                            have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                              (GermKit.U.standard Type) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _
                                                              (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q27 := (fun (q8 : Reidx q1)
                                                              (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Bool) (q10 : Rep q8.stage c q9) => have q25 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run
                                                              (q11.run i))) (q13 : Rep q11.stage i q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q11.run i)))
                                                              (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                              (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q14 (@Transfer.tr_std q11.stage Type Bool) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4
                                                              (fixed Bool)) _ c _ (fun i => q9 (q11.run i)) q15 (@Rep.reidx _ _ _ c q9 q10 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ i _ q12 q16 q13 :);
                                                              have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed Bool) c i) _ q17 :); have q19 := (Transfer.tr_eq _ _ (ieval c i) _ _ _ q18
                                                              (@Transfer.tr_std q11.stage Bool true) :); have q20 := (Transfer.tr_eq _ _ (ieval c i) _ _ _ q18 (@Transfer.tr_std q11.stage Bool false) :); have q23 := (fun
                                                              (q21 : ShelfModel.Sample) => q0 (q2 (q8.run (q11.run q21))) (q9 (q11.run q21)) (q12 q21) :); have q24 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q19 q20) q23 :);
                                                              (Transfer.doneBase q11.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q8) q25 :) :); (Transfer.discharge _ _ (Swatch q4) _ _ q7 q27 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
                                                            exact Transfer.doneClose _ _ q30); clear c i; intro capture c i); simp
    · rw [if_pos e, e, show t.proj s m _ = Hom.id _ from (t.covers hs hm).mask_true, Hom.id_comp]
    · rw [e,if_neg (by (suffices q0 : ¬false = true from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                           have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                           have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                           exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide),
        show t.proj s m _ = 0 from (t.covers hs hm).mask_false, show (0 : (t.Y s m).End).comp f = 0 by ext; simp, end_rank_zero]
  · intro A c d _ fits
    have slide : (t.lane s m A).comp (t.proj s m c) = (t.proj s m d).comp (t.lane s m A) :=
      (t.covers hs hm).slide_mask trivial fits
    change (t.lane s m A).image _ ≤ _
    rw [Hom.range, ← Hom.image_comp, ← Hom.comp_assoc, slide, Hom.comp_assoc, cross,
      ← Hom.comp_assoc, Hom.image_comp]
    exact Hom.image_le_range ..
