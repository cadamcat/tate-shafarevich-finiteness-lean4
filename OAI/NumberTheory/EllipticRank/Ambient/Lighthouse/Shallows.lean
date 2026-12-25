-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Drizzle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
open HMeasure Filter Classical
variable [PrismAPI] (z : Params) {p : HPrime}

def Dry (f : z.Flag p) : Prop :=
  heval (z.cloud p) (z.shade f) ≤ₐ[z.G.v] 0

lemma dry_empty : ∃ f : z.Flag p, z.Dry f := by
  let f : z.Flag p := Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)))
    (fun ρ => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → Prop) (fun ρ x => False) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) (Flag z p) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                             (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q29 := (fun (q6 : ShelfModel.Sample → ℕ)
                             (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q27 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                             have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :);
                             have q26 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) =>
                             have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
                             have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i =>
                             q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _
                             (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i =>
                             Atlas.Chip (q15 i (q4 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                             (fixed Prop) _ (fun i => Prop) q22 (@Transfer.tr_std q14.stage Type Prop) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q14.stage
                             ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) (fun ρ x => False)
                             (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                             ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (Flag z p) (fun i =>
                             ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, q4 (q14.run i)⟩, q6 (q14.run i)⟩, q8 (q14.run i)⟩, q15 i⟩) q21 q24 :); (Transfer.doneBase q14.stage _ q25 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q26 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q1 Type Nat.Primes) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q33 :)
                           exact Transfer.doneClose _ _ q35))
  refine ⟨f, ?_⟩
  have h : z.shade f = fun _ => 0 := by
    funext; (suffices q0 : ∀ (capture : StationField), ∀ {x7 : Nat.Primes}, ∀ (x8 : ℕ), ∀ (x9 : ℝ), ∀ (x10 : (p : Nat.Primes) → Atlas capture p x8 x9), ∀ (x11 : Atlas.Chip (x10 x7)), @Eq ℝ (@ite ℝ ((fun x => False) x11) (propDecidable
               ((fun x => False) x11)) 1 0) 0 from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q10 := fixed ℝ
                have q27 := @ite_internal q10 (qi2 ∈ f) (propDecidable (qi2 ∈ f)) 1 0
                have q71 := fun (q37 : ShelfModel.Stage) => have q69 := (fun (q38 : ShelfModel.Sample → StationField) (q39 : Rep q37 z.k q38) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                  (fixed StationField) _ z.k _ q38 (@Transfer.Prog.models_empty q37) q39 :); have q67 := (fun (q40 : ShelfModel.Sample → Nat.Primes) (q41 : Rep q37 p q40) => have q65 := (fun (q42 : ShelfModel.Sample → ℕ)
                  (q43 : Rep q37 z.n q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q42 q46 q43 :); have q63 := (fun (q44 : ShelfModel.Sample → ℝ) (q45 : Rep q37 z.bar q44) =>
                  have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q44 q47 q45 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q62 := (fun
                  (q50 : Reidx q37) (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q38 (q50.run i)) p (q42 (q50.run i)) (q44 (q50.run i))) (q52 : Rep q50.stage (maps z) q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                  StationField) (fixed StationField) _ z.k _ (fun i => q38 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q39 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                  q40 (q50.run i)) q53 (Rep.reidx q41 q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q42 (q50.run i)) q54 (Rep.reidx q43 q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q10 _ z.bar _ (fun i => q44 (q50.run i)) q55 (Rep.reidx q45 q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q51 q56 q52 :);
                  have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q51 i (q40 (q50.run i)))) (@Transfer.Prog.models_empty q50.stage)
                  (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q58 (@Transfer.tr_std q50.stage Type Prop) :);
                  have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (@Transfer.Prog.fits q50.stage
                  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) (fun ρ x => False) (Transfer.Prog.push
                  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (Flag z p) (fun i =>
                  ⟨⟨⟨⟨⟨PUnit.unit, q38 (q50.run i)⟩, q40 (q50.run i)⟩, q42 (q50.run i)⟩, q44 (q50.run i)⟩, q51 i⟩) q57 q60 :); (Transfer.doneBase q50.stage _ q61 :) :); (Transfer.discharge _ _ (atlases z) _ _ q49 q62 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type ℝ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
                  (@Transfer.tr_std q37 Type Nat.Primes) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 1) StationField) q69 :)
                have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q94 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q92 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
                  have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q90 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q89 := (fun (q15 : Reidx q1)
                  (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                  (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                  (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q19 (Rep.reidx q7 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q20 (Rep.reidx q9 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q21 q17 :);
                  have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q88 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q24.run i) (q4 (q15.run (q24.run i)))))
                  (q26 : Rep q24.stage qi2 q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type ℝ) :);
                  have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q15) q24) :);
                  have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q24.run i))) q29 (Rep.reidx (Rep.reidx q5 q15) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q24.run i))) q30 (Rep.reidx (Rep.reidx q7 q15) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q24.run i))) q31 (Rep.reidx
                  (Rep.reidx q9 q15) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q24.run i)) q32 (@Rep.reidx _ _ _ _ q16 q17 q24) :);
                  have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q16
                  (q24.run i) (q4 (q15.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q35
                  (@Transfer.tr_std q24.stage Type Prop) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q33 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (chip z p)
                  (fixed Prop)) _ f _ (fun i x => False) q36 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (chip z p) _ qi2 _ q25 q73 q26 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (chip z p)
                  (fixed Prop) f qi2) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f qi2) _ (fun i => False) (@Transfer.Prog.models_empty q24.stage) q75 :);
                  have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (qi2 ∈ f)) _ (fun i => False) q28 (Transfer.rep_truthData
                  (qi2 ∈ f) _ q77) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ 1 _ (fun i => 1) q78 (@Transfer.tr_std q24.stage ℝ 1) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ 0 _ (fun i =>
                  0) q79 (@Transfer.tr_std q24.stage ℝ 0) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q10 (truthData (qi2 ∈ f)) 1 0) _ q80 :); have q82 := (Transfer.tr_eq _ _ (shade z f qi2) _ _ _
                  (Transfer.rep_rewrite _ _ _ q27 _ _ q81) (@Transfer.tr_std q24.stage ℝ 0) :); have q86 : (∀ (q83 : ShelfModel.Sample), @Eq ℝ (@ite ℝ ((fun x => False) (q25 q83)) (propDecidable ((fun x => False) (q25 q83))) 1 0) 0) := (fun
                  (q83 : ShelfModel.Sample) => let q84 := (q15.run (q24.run q83) :); (@q0 (q2 q84) (q4 q84) (q6 q84) (q8 q84) (q16 (q24.run q83)) (q25 q83) :) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q82 q86) :) :);
                  (Transfer.discharge _ _ (chip z p) _ _ q23 q88 :) :); (Transfer.discharge _ _ (atlases z) _ _ q14 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
                  (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q96 :)
                exact Transfer.doneClose _ _ q98); rename_i qc0; clear p dry_empty f qc0; intro capture p capture capture capture _); exact if_neg id
  rw [Dry,h,heval_zero]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toSettings
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 : (Obj.El (fixed ℝ)) := max (0 - 0) 0
                          let q6 := Tropic.Step.zero q4
                          let q7 := Tropic.Op.sub q4 q5 (0 - 0)
                          let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 0 - 0) fun h => q6) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => q5) fun h =>
                            Tropic.Op.sub q4 q5 q6)) }
                          have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 0 (0 - 0) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) (Tropic.Op.subRow q4 q5 (0 - 0))
                          have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q8 4 _ 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
                          have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                          have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl)
                            (@Tropic.Op.subRow _ _ _)) _ q11
                          have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q6)
                          have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) q13
                          have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (Tropic.spot_intro q4 q8 0 (0 - 0) 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) q6 _
                            (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) (@Tropic.Op.subRow q4 q6 q6))) _ q9
                          let q20 := Tropic.Step.one q4
                          have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                          have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                          have q24 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q20 (And.left q22) (Tropic.Step.cmp_z _ _ _ _ q23)
                          have q38 := fun (q1 : ¬AlmostLE (Scale.v q2.G) 0 0) => have q21 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v q2.G) q20 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                            (byContradiction q21) q24 :); have q27 := (fun (q15 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 q7) => have q17 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q8 2 q7 13 rfl rfl) q15 :);
                            have q18 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q17 :); (Tropic.Lin.finish q4 q8 false q5 true (Tropic.Pack.spot (Nat.pow 13 3))
                            (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q18 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q27) q25 :);
                            have q29 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q5 q6) true (Tropic.Op.maxComp q4 (0 - 0) q6 q28) :); have q30 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q8 4 _ 13 rfl rfl) q29 :);
                            have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q7 _ q12) _ q31 :); have q36 := (fun (q33 : Tropic.Good q4 true true q7) => have q34 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q4 (0 - 0) q6) q33 :); (Tropic.Step.cmp_link _ _ _ _
                            (byContradiction q27) q25 q34 :) :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q32 0
                                                                    (@Tropic.checked q4 q8 _ 13 rfl rfl) q36 :)
                          exact byContradiction q38)

variable {z}

lemma Dry.union {f g : z.Flag p} (h : z.Dry f) (k : z.Dry g) :
    ∃ u : z.Flag p, z.Dry u ∧ ∀ c, c ∈ u ↔ c ∈ f ∨ c ∈ g := by
  let u : z.Flag p := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × (Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → Prop)) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop)) (fun ρ => Atlas.Chip
    ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) → Prop) (fun ρ c => (delta% (delta% ρ.1).2) c ∨ (delta% ρ.2) c) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × (Atlas.Chip ((delta% ρ.2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → Prop)) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop) (Flag z p) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → Prop) (Flag z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) f) g) (Flag z p) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                             (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q59 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q57 := (fun (q6 : ShelfModel.Sample → ℕ)
                             (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q55 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                             have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :);
                             have q54 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) =>
                             have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
                             have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i =>
                             q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _
                             (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :);
                             have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 i (q4 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q22 :);
                             have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q23 (@Transfer.tr_std q14.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _
                             (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q53 := (fun (q26 : Reidx q14.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run i) (q4 (q14.run (q26.run i)))) → Prop) (q28 : Rep q26.stage f q27) =>
                             have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q14) q26) :);
                             have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q5 q14) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                             (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q31
                             (Rep.reidx (Rep.reidx q9 q14) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run i)) q32
                             (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
                             (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 (q26.run i) (q4 (q14.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q35 (@Transfer.tr_std q26.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q52 := (fun
                             (q38 : Reidx q26.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run (q38.run i)) (q4 (q14.run (q26.run (q38.run i))))) → Prop) (q40 : Rep q38.stage g q39) =>
                             have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q14) q26) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx
                             (Rep.reidx q5 q14) q26) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q38) :);
                             have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q26) q38) :);
                             have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _
                             (@Rep.reidx _ _ _ _ q15 q16 q26) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q27 (q38.run i)) q45
                             (@Rep.reidx _ _ _ f q27 q28 q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ g _ q39 q46 q40 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 (q26.run (q38.run i)) (q4 (q14.run (q26.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage)
                             (@Transfer.Prog.rep_readType _ _ _ _ _ q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q48 (@Transfer.tr_std q38.stage Type Prop) :);
                             have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q38.stage
                             ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop)) × (Atlas.Chip
                             (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ c => ρ.1.2 c ∨ ρ.2 c) (Transfer.Prog.push
                             ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop)) (fun ρ => Atlas.Chip
                             (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip
                             (ρ.2 ρ.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z)
                             (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                             (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar)
                             (maps z)) f) g) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q26.run (q38.run i)))⟩, q4 (q14.run (q26.run (q38.run i)))⟩, q6 (q14.run (q26.run (q38.run i)))⟩, q8 (q14.run (q26.run (q38.run i)))⟩, q15
                             (q26.run (q38.run i))⟩, q27 (q38.run i)⟩, q39 i⟩) q47 q50 :); (Transfer.doneBase q38.stage _ q51 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q37 q52 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q25 q53 :) :);
                             (Transfer.discharge _ _ (atlases z) _ _ q13 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q61 :)
                           exact Transfer.doneClose _ _ q63))
  refine ⟨u,?_,by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {f g : Atlas.Chip (capture_3 p) → Prop} (c : Atlas.Chip
                     (capture_3 p)), (fun c => f c ∨ g c) c ↔ f c ∨ g c from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q10 := fixed ℝ
                      let q18 := atlases z
                      let q19 := maps z
                      let q26 := GermKit.U.standard Type
                      let q27 := chip z p
                      let q29 := fixed Prop
                      let q35 := Flag z p
                      have q136 := fun (q70 : ShelfModel.Stage) => have q134 := (fun (q71 : ShelfModel.Sample → StationField) (q72 : Rep q70 z.k q71) => have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                        (fixed StationField) _ z.k _ q71 (@Transfer.Prog.models_empty q70) q72 :); have q132 := (fun (q73 : ShelfModel.Sample → Nat.Primes) (q74 : Rep q70 p q73) => have q130 := (fun (q75 : ShelfModel.Sample → ℕ)
                        (q76 : Rep q70 z.n q75) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q75 q79 q76 :); have q128 := (fun (q77 : ShelfModel.Sample → ℝ) (q78 : Rep q70 z.bar q77) =>
                        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q77 q80 q78 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q81 :); have q127 := (fun
                        (q83 : Reidx q70) (q84 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q71 (q83.run i)) p (q75 (q83.run i)) (q77 (q83.run i))) (q85 : Rep q83.stage q19 q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ =>
                        StationField) (fixed StationField) _ z.k _ (fun i => q71 (q83.run i)) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q72 q83) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                        (fun i => q73 (q83.run i)) q86 (Rep.reidx q74 q83) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q75 (q83.run i)) q87 (Rep.reidx q76 q83) :);
                        have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q77 (q83.run i)) q88 (Rep.reidx q78 q83) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q84 q89 q85 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q90 :); have q92 := (Transfer.Prog.models_push _
                        (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q84 i (q73 (q83.run i)))) (@Transfer.Prog.models_empty q83.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q92
                        (@Transfer.tr_std q83.stage Type Prop) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q126 := (fun (q95 : Reidx q83.stage) (q96 : (i : ShelfModel.Sample) → Atlas.Chip (q84
                        (q95.run i) (q73 (q83.run (q95.run i)))) → Prop) (q97 : Rep q95.stage f q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q71 (q83.run (q95.run i)))
                        (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q72 q83) q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q73 (q83.run (q95.run i))) q98 (Rep.reidx
                        (Rep.reidx q74 q83) q95) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q75 (q83.run (q95.run i))) q99 (Rep.reidx (Rep.reidx q76 q83) q95) :);
                        have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q77 (q83.run (q95.run i))) q100 (Rep.reidx (Rep.reidx q78 q83) q95) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q84 (q95.run i)) q101 (@Rep.reidx _ q18 _ q19 q84 q85 q95) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                        (ρ.2 ρ.1.1.1.2)) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q84 (q95.run i) (q73 (q83.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) q103 :);
                        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q104 (@Transfer.tr_std q95.stage Type Prop) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :);
                        have q125 := (fun (q107 : Reidx q95.stage) (q108 : (i : ShelfModel.Sample) → Atlas.Chip (q84 (q95.run (q107.run i)) (q73 (q83.run (q95.run (q107.run i))))) → Prop) (q109 : Rep q107.stage g q108) =>
                        have q110 := (Rep.reidx (Rep.reidx (Rep.reidx q76 q83) q95) q107 :); have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q83) q95) q107 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                        (fixed StationField) _ z.k _ (fun i => q71 (q83.run (q95.run (q107.run i)))) (@Transfer.Prog.models_empty q107.stage) q111 :); have q113 := (Rep.reidx (Rep.reidx (Rep.reidx q74 q83) q95) q107 :);
                        have q114 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q73 (q83.run (q95.run (q107.run i)))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                        (fun i => q75 (q83.run (q95.run (q107.run i)))) q114 q110 :); have q116 := (Rep.reidx (Rep.reidx (Rep.reidx q78 q83) q95) q107 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q77
                        (q83.run (q95.run (q107.run i)))) q115 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q84 (q95.run (q107.run i))) q117
                        (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q84 q85 q95) q107) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) q35 _ f _ (fun i => q96 (q107.run i)) q118
                        (@Rep.reidx _ q35 _ f q96 q97 q107) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) q35 _ g _ q108 q119 q109 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type) q26 _ q27 _ (fun i => Atlas.Chip (q84 (q95.run (q107.run i)) (q73 (q83.run (q95.run (q107.run i)))))) (@Transfer.Prog.models_empty q107.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q118) :);
                        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q121 (@Transfer.tr_std q107.stage Type Prop) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :);
                        have q124 := (@Transfer.Prog.fits q107.stage ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip
                        (ρ.2 ρ.1.1.1.2) → Prop)) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ c => ρ.1.2 c ∨ ρ.2 c) (Transfer.Prog.push
                        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop)) (fun ρ => Atlas.Chip
                        (ρ.1.2 ρ.1.1.1.1.2) → Prop) q35 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip
                        (ρ.2 ρ.1.1.1.2) → Prop) q35 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) f) g) q35 (fun i =>
                        ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q71 (q83.run (q95.run (q107.run i)))⟩, q73 (q83.run (q95.run (q107.run i)))⟩, q75 (q83.run (q95.run (q107.run i)))⟩, q77 (q83.run (q95.run (q107.run i)))⟩, q84 (q95.run (q107.run i))⟩, q96
                        (q107.run i)⟩, q108 i⟩) q120 q123 :); (Transfer.doneBase q107.stage _ q124 :) :); (Transfer.discharge _ _ q35 _ _ q106 q125 :) :); (Transfer.discharge _ _ q35 _ _ q94 q126 :) :);
                        (Transfer.discharge _ _ q18 _ _ q82 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type ℝ) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type ℕ) q130 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 Type Nat.Primes) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) StationField) q134 :)
                      have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                        (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q168 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q166 := (fun (q6 : ShelfModel.Sample → ℕ)
                        (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q164 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q163 := (fun
                        (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                        StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                        (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :);
                        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q28 := (Transfer.Prog.models_push _
                        (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q28
                        (@Transfer.tr_std q15.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q162 := (fun (q32 : Reidx q15.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Chip (q16
                        (q32.run i) (q4 (q15.run (q32.run i)))) → Prop) (q34 : Rep q32.stage f q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q32.run i)))
                        (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q15) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run i))) q36 (Rep.reidx
                        (Rep.reidx q5 q15) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q7 q15) q32) :);
                        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run i))) q38 (Rep.reidx (Rep.reidx q9 q15) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run i)) q39 (@Rep.reidx _ q18 _ q19 q16 q17 q32) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                        (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q32.run i) (q4 (q15.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q41 :);
                        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q42 (@Transfer.tr_std q32.stage Type Prop) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :);
                        have q161 := (fun (q45 : Reidx q32.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i))))) → Prop) (q47 : Rep q45.stage g q46) =>
                        have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q32.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx
                        (Rep.reidx q3 q15) q32) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run (q45.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q32) q45) :);
                        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run (q45.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q32) q45) :);
                        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run (q45.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q32) q45) :); have q52 := (Transfer.Prog.models_push _
                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run (q45.run i))) q51 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q32) q45) :);
                        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q52 :); have q154 := (fun (q54 : Obj.El q27) (q55 : Reidx q45.stage) (q56 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q32.run
                        (q45.run (q55.run i))) (q4 (q15.run (q32.run (q45.run (q55.run i))))))) (q57 : Rep q55.stage q54 q56) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q32) q45) q55 :); have q59 := (Rep.reidx
                        (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q32) q45) q55 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q45) q55 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                        (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q32.run (q45.run (q55.run i))))) (@Transfer.Prog.models_empty q55.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                        (fun i => q4 (q15.run (q32.run (q45.run (q55.run i))))) q61 q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run (q45.run (q55.run i))))) q62 q58 :);
                        have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q32) q45) q55 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run (q45.run
                        (q55.run i))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run (q45.run (q55.run i)))) q65 (@Rep.reidx _ q18 _ q19 _
                        (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q32) q45) q55) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q66 :); have q68 := (Transfer.Prog.models_push _
                        (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q32.run (q45.run (q55.run i))) (q4 (q15.run (q32.run (q45.run (q55.run i))))))) (@Transfer.Prog.models_empty q55.stage) q67 :);
                        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q68 (@Transfer.tr_std q55.stage Type Prop) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                        (ρ.2 ρ.1.1.1.2) → Prop) q35 _ f _ (fun i => q33 (q45.run (q55.run i))) q66 (@Rep.reidx _ q35 _ f _ (@Rep.reidx _ q35 _ f q33 q34 q45) q55) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                        (ρ.1.2 ρ.1.1.1.1.2) → Prop) q35 _ g _ (fun i => q46 (q55.run i)) q137 (Rep.reidx q47 q55) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ q138 :);
                        have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q27 q29) _ u _ (fun i c => q33 (q45.run (q55.run i)) c ∨ q46 (q55.run i) c) q69 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
                        ρ.1.1.2) q27 _ q54 _ q56 q140 q57 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q29 u q54) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (ieval u q54) _
                        (fun i => q33 (q45.run (q55.run i)) (q56 i) ∨ q46 (q55.run i) (q56 i)) (@Transfer.Prog.models_empty q55.stage) q142 :); have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q143 :);
                        have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q27 q29) _ f _ (fun i => q33 (q45.run (q55.run i))) q69 (@Rep.reidx _ q35 _ f _ (@Rep.reidx _ q35 _ f q33 q34 q45) q55) :);
                        have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ q54 _ q56 q145 q57 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q29 f q54) _ q146 :);
                        have q148 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (ieval f q54) _ (fun i => q33 (q45.run (q55.run i)) (q56 i)) (@Transfer.Prog.models_empty q55.stage) q147 :); have q149 := (Transfer.Prog.tr_readProp _
                        (fun ρ => ρ.2) _ _ q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q29 g q54) _ (@Transfer.Prog.models_push _ _ _ q27 _ q54 _ q56 (@Transfer.Prog.models_push _ _ _ _ _ g _ _ q69
                        (Rep.reidx q47 q55)) q57) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (ieval g q54) _ (fun i => q46 (q55.run i) (q56 i)) (@Transfer.Prog.models_empty q55.stage) q150 :);
                        have q152 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q151 :); (Transfer.tr_iff (q54 ∈ u) _ _ _ q144 (Transfer.tr_or (q54 ∈ f) (q54 ∈ g) _ _ q149 q152) :) :); have q155 := (Transfer.tr_all q27 _ (fun c =>
                        c ∈ u ↔ c ∈ f ∨ c ∈ g) (fun i c => q33 (q45.run i) c ∨ q46 i c ↔ q33 (q45.run i) c ∨ q46 i c) q53 q154 :);
                        have q159 : (∀ (q156 : ShelfModel.Sample) (c : Atlas.Chip (q16 (q32.run (q45.run q156)) (q4 (q15.run (q32.run (q45.run q156)))))), (fun c => q33 (q45.run q156) c ∨ q46 q156 c) c ↔ q33
                          (q45.run q156) c ∨ q46 q156 c) := (fun (q156 : ShelfModel.Sample) => let q157 := (q15.run (q32.run (q45.run q156)) :); (@q0 (q2 q157) (q4 q157) (q6 q157) (q8 q157) (q16 (q32.run (q45.run q156))) (q33
                        (q45.run q156)) (q46 q156) :) :); (Transfer.doneBase q45.stage _ (Transfer.finish _ _ q155 q159) :) :); (Transfer.discharge _ _ q35 _ _ q44 q161 :) :); (Transfer.discharge _ _ q35 _ _ q31 q162 :) :);
                        (Transfer.discharge _ _ q18 _ _ q14 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q166 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q170 :)
                      exact Transfer.doneClose _ _ q172); clear p union f g h k u; intro capture p capture capture capture f g); exact fun _ => Iff.rfl⟩
  have b : heval (z.cloud p) (z.shade u) ≤
      heval (z.cloud p) (z.shade f) + heval (z.cloud p) (z.shade g) := by
    (suffices q0 : ∀ (capture : StationField), ∀ {x10 : Nat.Primes}, ∀ (x11 : ℕ), ∀ (x12 : ℝ), ∀ (x13 : (p : Nat.Primes) → Atlas capture p x11 x12), ∀ {x14 : Atlas.Chip (x13 x10) → Prop}, ∀ {x15 : Atlas.Chip (x13 x10) → Prop}, @LE.le ℝ _
       (@FMeasure.eval (Atlas.Chip (x13 x10)) (Atlas.measure (x13 x10)) (fun (x : Atlas.Chip (x13 x10)) => @ite ℝ ((fun c => x14 c ∨ x15 c) x) (propDecidable ((fun c => x14 c ∨ x15 c) x)) 1 0)) (((Atlas.measure (x13 x10)).eval fun x =>
       if x14 x then 1 else 0) + (Atlas.measure (x13 x10)).eval fun x => if x15 x then 1 else 0) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q10 := fixed ℝ
        let q18 := atlases z
        let q19 := maps z
        let q26 := GermKit.U.standard Type
        let q27 := chip z p
        let q29 := fixed Prop
        let q35 := Flag z p
        let q48 := cloud z p
        let q49 := HFinset.pred (supp q48)
        let q50 := opackOn q49 (shade z u)
        have q144 := fun (q78 : ShelfModel.Stage) => have q142 := (fun (q79 : ShelfModel.Sample → StationField) (q80 : Rep q78 z.k q79) => have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q79
          (@Transfer.Prog.models_empty q78) q80 :); have q140 := (fun (q81 : ShelfModel.Sample → Nat.Primes) (q82 : Rep q78 p q81) => have q138 := (fun (q83 : ShelfModel.Sample → ℕ) (q84 : Rep q78 z.n q83) =>
          have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q83 q87 q84 :); have q136 := (fun (q85 : ShelfModel.Sample → ℝ) (q86 : Rep q78 z.bar q85) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ q85 q88 q86 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q89 :); have q135 := (fun (q91 : Reidx q78)
          (q92 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q79 (q91.run i)) p (q83 (q91.run i)) (q85 (q91.run i))) (q93 : Rep q91.stage q19 q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ z.k _ (fun i => q79 (q91.run i)) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q80 q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q81 (q91.run i)) q94
          (Rep.reidx q82 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q83 (q91.run i)) q95 (Rep.reidx q84 q91) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i =>
          q85 (q91.run i)) q96 (Rep.reidx q86 q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q92 q97 q93 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q92 i (q81 (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) q99 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q100 (@Transfer.tr_std q91.stage Type Prop) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q134 := (fun
          (q103 : Reidx q91.stage) (q104 : (i : ShelfModel.Sample) → Atlas.Chip (q92 (q103.run i) (q81 (q91.run (q103.run i)))) → Prop) (q105 : Rep q103.stage f q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ z.k _ (fun i => q79 (q91.run (q103.run i))) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx (Rep.reidx q80 q91) q103) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
          (fun i => q81 (q91.run (q103.run i))) q106 (Rep.reidx (Rep.reidx q82 q91) q103) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q83 (q91.run (q103.run i))) q107 (Rep.reidx
          (Rep.reidx q84 q91) q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q85 (q91.run (q103.run i))) q108 (Rep.reidx (Rep.reidx q86 q91) q103) :); have q110 := (Transfer.Prog.models_push _
          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q92 (q103.run i)) q109 (@Rep.reidx _ q18 _ q19 q92 q93 q103) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
          (ρ.2 ρ.1.1.1.2)) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q92 (q103.run i) (q81 (q91.run (q103.run i))))) (@Transfer.Prog.models_empty q103.stage) q111 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q112 (@Transfer.tr_std q103.stage Type Prop) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q113 :);
          have q133 := (fun (q115 : Reidx q103.stage) (q116 : (i : ShelfModel.Sample) → Atlas.Chip (q92 (q103.run (q115.run i)) (q81 (q91.run (q103.run (q115.run i))))) → Prop) (q117 : Rep q115.stage g q116) => have q118 := (Rep.reidx
          (Rep.reidx (Rep.reidx q84 q91) q103) q115 :); have q119 := (Rep.reidx (Rep.reidx (Rep.reidx q80 q91) q103) q115 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q79
          (q91.run (q103.run (q115.run i)))) (@Transfer.Prog.models_empty q115.stage) q119 :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q82 q91) q103) q115 :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q81 (q91.run (q103.run (q115.run i)))) q120 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q83 (q91.run (q103.run (q115.run i)))) q122 q118 :);
          have q124 := (Rep.reidx (Rep.reidx (Rep.reidx q86 q91) q103) q115 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q85 (q91.run (q103.run (q115.run i)))) q123 q124 :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q92 (q103.run (q115.run i))) q125 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q92 q93 q103) q115) :);
          have q127 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) q35 _ f _ (fun i => q104 (q115.run i)) q126 (@Rep.reidx _ q35 _ f q104 q105 q115) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) q35 _ g _ q116 q127 q117 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q92 (q103.run (q115.run i)) (q81 (q91.run (q103.run (q115.run i))))))
          (@Transfer.Prog.models_empty q115.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q126) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q129 (@Transfer.tr_std q115.stage Type Prop) :);
          have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :); have q132 := (@Transfer.Prog.fits q115.stage
          ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop)) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ =>
          Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ c => ρ.1.2 c ∨ ρ.2 c) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop)) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) q35
          (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) q35 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) f) g) q35 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q79 (q91.run (q103.run (q115.run i)))⟩, q81 (q91.run (q103.run (q115.run i)))⟩, q83 (q91.run (q103.run
          (q115.run i)))⟩, q85 (q91.run (q103.run (q115.run i)))⟩, q92 (q103.run (q115.run i))⟩, q104 (q115.run i)⟩, q116 i⟩) q128 q131 :); (Transfer.doneBase q115.stage _ q132 :) :); (Transfer.discharge _ _ q35 _ _ q114 q133 :) :);
          (Transfer.discharge _ _ q35 _ _ q102 q134 :) :); (Transfer.discharge _ _ q18 _ _ q90 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 Type ℝ) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q78 Type ℕ) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 Type Nat.Primes) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 1) StationField) q142 :)
        let q148 := Arr q27 q29
        let q160 := Arr q27 q10
        let q164 := heval q48 (shade z f)
        let q165 := heval q48 (shade z g)
        let q166 := opackOn q49 (shade z f)
        let q199 := opackOn q49 (shade z g)
        have q251 := fun (q1 : ShelfModel.Stage) => have q249 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q247 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q245 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q243 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q242 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
          (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q28
          (@Transfer.tr_std q15.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q241 := (fun (q32 : Reidx q15.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q32.run i) (q4
          (q15.run (q32.run i)))) → Prop) (q34 : Rep q32.stage f q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q32.run i)))
          (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q15) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run i))) q36 (Rep.reidx
          (Rep.reidx q5 q15) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q7 q15) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run i))) q38 (Rep.reidx (Rep.reidx q9 q15) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16
          (q32.run i)) q39 (@Rep.reidx _ q18 _ q19 q16 q17 q32) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i =>
          Atlas.Chip (q16 (q32.run i) (q4 (q15.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q42
          (@Transfer.tr_std q32.stage Type Prop) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q240 := (fun (q45 : Reidx q32.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q32.run
          (q45.run i)) (q4 (q15.run (q32.run (q45.run i))))) → Prop) (q47 : Rep q45.stage g q46) => have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q32.run (q45.run i))))
          (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run (q45.run i)))) q51
          (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q32) q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run (q45.run i)))) q52 (Rep.reidx (Rep.reidx
          (Rep.reidx q7 q15) q32) q45) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run (q45.run i)))) q53 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q32) q45) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run (q45.run i))) q54 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q32) q45) :);
          have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run
          (q45.run i)))))) (@Transfer.Prog.models_empty q45.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@cloud._proof_1 qi1 z p) _ q55 :); have q59 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Type)
          (fun ρ => FMeasure ρ.2) (HMeasure q27) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q27) q48 (fun i => ⟨PUnit.unit, Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))⟩) (fun i =>
          Atlas.measure (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))) q57 q58 :); have q158 := (fun (q60 : Obj.El q27) (q61 : Reidx q45.stage) (q62 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q32.run (q45.run
          (q61.run i))) (q4 (q15.run (q32.run (q45.run (q61.run i))))))) (q63 : Rep q61.stage q60 q62) => have q64 := (@ite_internal q10 (q60 ∈ u) (propDecidable (q60 ∈ u)) 1 0 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q26 _ q10 _ (fun i => ℝ) (@Transfer.Prog.models_empty q61.stage) (@Transfer.tr_std q61.stage Type ℝ) :); have q66 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q32) q45) q61 :); have q67 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q5 q15) q32) q45) q61 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q45) q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
          (fun i => q2 (q15.run (q32.run (q45.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run (q45.run
          (q61.run i))))) q69 q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run (q45.run (q61.run i))))) q70 q66 :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q15) q32) q45) q61 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run (q45.run (q61.run i))))) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run (q45.run (q61.run i)))) q73 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q32) q45) q61) :);
          have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q32.run (q45.run (q61.run i))) (q4
          (q15.run (q32.run (q45.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q76 (@Transfer.tr_std q61.stage Type Prop) :);
          have q145 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → Prop) q35 _ f _ (fun i => q33 (q45.run (q61.run i))) q74 (@Rep.reidx _ q35 _ f _ (@Rep.reidx _ q35 _ f q33 q34 q45) q61) :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) q35 _ g _ (fun i => q46 (q61.run i)) q145 (Rep.reidx q47 q61) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q144) _ q146 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q148 _ u _ (fun i c => q33 (q45.run (q61.run i)) c ∨ q46 (q61.run i) c) q77 q147 :);
          have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ q60 _ q62 q149 q63 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q29 u q60) _ q150 :); have q152 := (Transfer.Prog.models_push _
          (fun ρ => Prop) q29 _ (ieval u q60) _ (fun i => q33 (q45.run (q61.run i)) (q62 i) ∨ q46 (q61.run i) (q62 i)) (@Transfer.Prog.models_empty q61.stage) q151 :); have q153 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q152 :);
          have q154 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (truthData (q60 ∈ u)) _ (fun i => q33 (q45.run (q61.run i)) (q62 i) ∨ q46 (q61.run i) (q62 i)) q65 (Transfer.rep_truthData (q60 ∈ u) _ q153) :);
          have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ 1 _ (fun i => 1) q154 (@Transfer.tr_std q61.stage ℝ 1) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ 0 _ (fun i => 0) q155
          (@Transfer.tr_std q61.stage ℝ 0) :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q10 (truthData (q60 ∈ u)) 1 0) _ q156 :); (Transfer.rep_rewrite _ _ _ q64 _ _ q157 :) :); have q159 := (opackOn_rep q27 _
          (shade z u) _ _ (fun (i : ShelfModel.Sample) => fun (x : Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))) => @ite ℝ (q33 (q45.run i) x ∨ q46 i x) (propDecidable (q33 (q45.run i) x ∨ q46 i x)) 1 0) q56
          (@Transfer.tr_std q45.stage Type ℝ) q158 q49 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q160 _ q50 _ (fun (i : ShelfModel.Sample) => fun (x : Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run
          (q45.run i)))))) => @ite ℝ (q33 (q45.run i) x ∨ q46 i x) (propDecidable (q33 (q45.run i) x ∨ q46 i x)) 1 0) q59 q159 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q27 q48 q50) _ q161 :);
          have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (heval q48 (shade z u)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))) (Atlas.measure
          (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))) (fun (x : Atlas.Chip (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))) => @ite ℝ (q33 (q45.run i) x ∨ q46 i x) (propDecidable (q33
          (q45.run i) x ∨ q46 i x)) 1 0)) (@Transfer.Prog.models_empty q45.stage) q162 :); have q194 := (fun (q167 : Obj.El q27) (q168 : Reidx q45.stage) (q169 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q32.run (q45.run (q168.run i))) (q4
          (q15.run (q32.run (q45.run (q168.run i))))))) (q170 : Rep q168.stage q167 q169) => have q171 := (@ite_internal q10 (q167 ∈ f) (propDecidable (q167 ∈ f)) 1 0 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q10 _
          (fun i => ℝ) (@Transfer.Prog.models_empty q168.stage) (@Transfer.tr_std q168.stage Type ℝ) :); have q173 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q32) q45) q168 :); have q174 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q15) q32) q45) q168 :); have q175 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q45) q168 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
          (q15.run (q32.run (q45.run (q168.run i))))) (@Transfer.Prog.models_empty q168.stage) q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run (q45.run
          (q168.run i))))) q176 q174 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q32.run (q45.run (q168.run i))))) q177 q173 :); have q179 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q15) q32) q45) q168 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q32.run (q45.run (q168.run i))))) q178 q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run (q45.run (q168.run i)))) q180 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q32) q45) q168) :);
          have q182 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q32.run (q45.run (q168.run i))) (q4
          (q15.run (q32.run (q45.run (q168.run i))))))) (@Transfer.Prog.models_empty q168.stage) q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q183 (@Transfer.tr_std q168.stage Type Prop) :);
          have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q148 _ f _ (fun i => q33 (q45.run (q168.run i))) q184 (@Rep.reidx _ q35 _ f _ (@Rep.reidx _ q35 _ f q33 q34 q45) q168) :); have q186 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q27 _ q167 _ q169 q185 q170 :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 q29 f q167) _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (ieval f q167) _
          (fun i => q33 (q45.run (q168.run i)) (q169 i)) (@Transfer.Prog.models_empty q168.stage) q187 :); have q189 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _
          (truthData (q167 ∈ f)) _ (fun i => q33 (q45.run (q168.run i)) (q169 i)) q172 (Transfer.rep_truthData (q167 ∈ f) _ q189) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ 1 _ (fun i => 1) q190
          (@Transfer.tr_std q168.stage ℝ 1) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ 0 _ (fun i => 0) q191 (@Transfer.tr_std q168.stage ℝ 0) :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _
          (@icond._proof_1 q10 (truthData (q167 ∈ f)) 1 0) _ q192 :); (Transfer.rep_rewrite _ _ _ q171 _ _ q193 :) :); have q195 := (opackOn_rep q27 _ (shade z f) _ _ (fun i x => if q33 (q45.run i) x then 1 else 0) q56
          (@Transfer.tr_std q45.stage Type ℝ) q194 q49 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q160 _ q166 _ (fun i x => if q33 (q45.run i) x then 1 else 0) q59 q195 :);
          have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q27 q48 q166) _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q164 _ (fun i => (Atlas.measure (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run
          (q45.run i)))))).eval fun x => if q33 (q45.run i) x then 1 else 0) (@Transfer.Prog.models_empty q45.stage) q197 :); have q227 := (fun (q200 : Obj.El q27) (q201 : Reidx q45.stage) (q202 : (i : ShelfModel.Sample) → Atlas.Chip (q16
          (q32.run (q45.run (q201.run i))) (q4 (q15.run (q32.run (q45.run (q201.run i))))))) (q203 : Rep q201.stage q200 q202) => have q204 := (@ite_internal q10 (q200 ∈ g) (propDecidable (q200 ∈ g)) 1 0 :);
          have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q10 _ (fun i => ℝ) (@Transfer.Prog.models_empty q201.stage) (@Transfer.tr_std q201.stage Type ℝ) :); have q206 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q7 q15) q32) q45) q201 :); have q207 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q32) q45) q201 :); have q208 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q45) q201 :);
          have q209 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q32.run (q45.run (q201.run i))))) (@Transfer.Prog.models_empty q201.stage) q208 :);
          have q210 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q32.run (q45.run (q201.run i))))) q209 q207 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run (q32.run (q45.run (q201.run i))))) q210 q206 :); have q212 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q32) q45) q201 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
          (fun i => q8 (q15.run (q32.run (q45.run (q201.run i))))) q211 q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q32.run (q45.run
          (q201.run i)))) q213 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q32) q45) q201) :); have q215 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q214 :);
          have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q32.run (q45.run (q201.run i))) (q4 (q15.run (q32.run (q45.run (q201.run i))))))) (@Transfer.Prog.models_empty q201.stage) q215 :);
          have q217 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q29 _ (fun i => Prop) q216 (@Transfer.tr_std q201.stage Type Prop) :); have q218 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q148 _ g _ (fun i => q46
          (q201.run i)) q217 (@Rep.reidx _ q35 _ g q46 q47 q201) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ q200 _ q202 q218 q203 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q27 q29 g q200) _ q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (ieval g q200) _ (fun i => q46 (q201.run i) (q202 i)) (@Transfer.Prog.models_empty q201.stage) q220 :);
          have q222 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => Prop) q29 _ (truthData (q200 ∈ g)) _ (fun i => q46 (q201.run i) (q202 i)) q205 (Transfer.rep_truthData
          (q200 ∈ g) _ q222) :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ 1 _ (fun i => 1) q223 (@Transfer.tr_std q201.stage ℝ 1) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ 0 _ (fun i =>
          0) q224 (@Transfer.tr_std q201.stage ℝ 0) :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q10 (truthData (q200 ∈ g)) 1 0) _ q225 :); (Transfer.rep_rewrite _ _ _ q204 _ _ q226 :) :);
          have q228 := (opackOn_rep q27 _ (shade z g) _ _ (fun i x => if q46 i x then 1 else 0) q56 (@Transfer.tr_std q45.stage Type ℝ) q227 q49 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q160 _ q199 _ (fun i x =>
          if q46 i x then 1 else 0) q59 q228 :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q27 q48 q199) _ q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q165 _ (fun i => (Atlas.measure (q16
          (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))).eval fun x => if q46 i x then 1 else 0) q198 q230 :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q164 q165) _ q231 :);
          have q233 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q164 + q165) _ (fun i => ((Atlas.measure (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))).eval fun x => if q33
          (q45.run i) x then 1 else 0) + (Atlas.measure (q16 (q32.run (q45.run i)) (q4 (q15.run (q32.run (q45.run i)))))).eval fun x => if q46 i x then 1 else 0) q163 q232 :); have q234 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q233 :); have q238 : (∀ (q235 : ShelfModel.Sample), @LE.le ℝ _ (@FMeasure.eval (Atlas.Chip (q16 (q32.run (q45.run q235)) (q4 (q15.run (q32.run (q45.run q235)))))) (Atlas.measure (q16 (q32.run (q45.run q235)) (q4
                                      (q15.run (q32.run (q45.run q235)))))) (fun (x : Atlas.Chip (q16 (q32.run (q45.run q235)) (q4 (q15.run (q32.run (q45.run q235)))))) => @ite ℝ ((fun c => q33 (q45.run q235) c ∨ q46 q235 c) x)
                                      (propDecidable ((fun c => q33 (q45.run q235) c ∨ q46 q235 c) x)) 1 0)) (((Atlas.measure (q16 (q32.run (q45.run q235)) (q4 (q15.run (q32.run (q45.run q235)))))).eval fun x => if q33
                                      (q45.run q235) x then 1 else 0) + (Atlas.measure (q16 (q32.run (q45.run q235)) (q4 (q15.run (q32.run (q45.run q235)))))).eval fun x => if q46 q235 x then 1 else 0)) := (fun (q235 : ShelfModel.Sample) =>
          let q236 := (q15.run (q32.run (q45.run q235)) :); (@q0 (q2 q236) (q4 q236) (q6 q236) (q8 q236) (q16 (q32.run (q45.run q235))) (q33 (q45.run q235)) (q46 q235) :) :); (Transfer.doneBase q45.stage _
          (Transfer.finish _ _ q234 q238) :) :); (Transfer.discharge _ _ q35 _ _ q44 q240 :) :); (Transfer.discharge _ _ q35 _ _ q31 q241 :) :); (Transfer.discharge _ _ q18 _ _ q14 q242 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℝ) q243 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q245 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q247 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q249 :)
        exact Transfer.doneClose _ _ q251); clear p union f g h k u; intro capture p capture capture capture f g)
    rw [← FMeasure.eval_add]
    refine FMeasure.mono_on _ (fun c _ => ?_)
    dsimp; split_ifs <;> norm_num
    grind
  unfold Dry at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.v z.G
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := heval (cloud z p) (shade z u) - 0
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   have q9 := Tropic.Op.subRow q5 (heval (cloud z p) (shade z u)) (Tropic.Step.zero q5)
   let q10 := Tropic.Step.one q5
   let q11 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max (heval (cloud z p) (shade z g) - 0) 0) fun h => q10) (Tropic.fork q5 2 (fun h => q7) fun h => q8))
                                      (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q6) fun h => Tropic.Step.zero q5) (Tropic.fork q5 6 (fun h => heval (cloud z p) (shade z u)) fun h => Tropic.Op.sub q5 q7 q6))) (Tropic.fork q5 11
     (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => heval (cloud z p) (shade z f)) fun h => heval (cloud z p) (shade z g)) (Tropic.fork q5 10 (fun h => heval (cloud z p) (shade z f) + heval (cloud z p) (shade z g)) fun h => Tropic.Op.sub q5
     (heval (cloud z p) (shade z u)) (heval (cloud z p) (shade z f) + heval (cloud z p) (shade z g)))) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => heval (cloud z p) (shade z f) - 0) fun h => Tropic.Op.sub q5 (max (heval (cloud z p)
     (shade z f) - 0) 0) (heval (cloud z p) (shade z f) - 0)) (Tropic.fork q5 14 (fun h => max (heval (cloud z p) (shade z f) - 0) 0) (Tropic.fork q5 15 (fun h => heval (cloud z p) (shade z g) - 0) fun h => Tropic.Op.sub q5 (max (heval
     (cloud z p) (shade z g) - 0) 0) (heval (cloud z p) (shade z g) - 0))))) }
   have q12 := Tropic.spot_intro q5 q11 5 (Tropic.Step.zero q5) 35 rfl rfl
   have q13 := Tropic.spot_intro q5 q11 6 (heval (cloud z p) (shade z u)) 35 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 4 q6 35 rfl rfl) _ _ q12 _ _ q13 q9
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 7 _ 35 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q6 35 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) _ _ q12 q7 _ (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _
     (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 8 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 10 _ 35 rfl rfl) rfl)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 15 _ 35 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q5 q11 9 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q11 _
     (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 0 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 14 _ 35 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 11 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 10 _ 35 rfl rfl) _ _ q13 (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 35 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q5 q11 8 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ q20
   have q23 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) _ _ q12 q7 _ (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q29 := And.right (And.right (Settings.gaps z.toSettings))
   have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) z.bar q10) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
   have q31 := Tropic.Step.cmp_link q5 (Scale.v z.r) z.bar q10 (And.left (And.right q29)) (Tropic.Step.cmp_z _ _ _ _ q30)
   have q37 := Tropic.spot_intro q5 q11 11 (Tropic.Op.sub q5 (heval (cloud z p) (shade z u)) (heval (cloud z p) (shade z f) + heval (cloud z p) (shade z g))) 35 rfl rfl
   have q38 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (heval (cloud z p) (shade z u)) (heval (cloud z p) (shade z f) + heval (cloud z p) (shade z g)))) (@Tropic.Op.leSub q5 _ _) b
   let q45 := Tropic.Step.two q5
   have q51 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 1))) 35 rfl rfl
   have q59 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q11 13 _ 35 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q62 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q11 16 _ 35 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q75 := Tropic.spot_intro q5 q11 0 (max (heval (cloud z p) (shade z g) - 0) 0) 35 rfl rfl
   have q76 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q10 (max (heval (cloud z p) (shade z g) - 0) 0)) (@Iff.refl _) k
   have q77 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) 35 rfl rfl
   have q79 := fun (q1 : ¬AlmostLE q2 (heval (cloud z p) (shade z u)) 0) => have q28 := (fun (q27 : ¬Tropic.Cmp q5 q2 q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q28) q31 :);
     have q34 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q24 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q22 :); have q25 := (Tropic.Lin.ofGood _ _ false q7 false _ _
     (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 35 3)) q25 :);
     (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0
     (@Tropic.checked q5 q11 _ 35 rfl rfl) q32 :) :); have q35 := (Tropic.Step.of_zero _ _ true (byContradiction q34) :); have q36 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q11 7 _ 35 rfl rfl) q35 :);
     have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q37 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q8 _ q21) _ q39 :); have q44 := (fun (q42 : Tropic.Good q5 false false q8) => Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3)))) (@Tropic.Lin.plus q5 q11 _ q7 _ q23 _ (@Tropic.Lin.plus q5 q11 _ q7 _ (Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl) _ (@Tropic.Lin.ofGood q5 q11 _ q7 _ q8 _
     (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) q42))) 0 (@Tropic.checked q5 q11 _ 35 rfl rfl) q32 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl)
     (byContradiction q28) q31 (Tropic.Mag.rootMark q5 q2) :); have q53 := (fun (q48 : ¬Tropic.Cmp q5 q45 q7 q8) => have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) q48 :);
     have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 35 3)) q49 :); (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot
     (Nat.pow 35 2)) (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q50) 0 q51 q32 :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) (byContradiction q53) q32 (Tropic.Mag.twoMark q5 q2) :); have q57 := (fun (q41 : Tropic.Promo q5 true q8 (max (heval (cloud z p)
     (shade z f) - 0) 0)) => have q46 := (Tropic.Step.cmp_link _ q45 _ _ (@Tropic.Step.promo_cmp q5 q8 _ _ q41) q44 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q11 q2 q45 q8 _ (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q11 14 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q41) q44 (@Tropic.Mag.twoMark q5 q2)) _ q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 14 _ 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 1 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q46 _ (Tropic.Mag.plus _ _ _ _ q47 _ q55) (@Tropic.checked q5 q11 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :);
     have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 14 _ 35 rfl rfl) q57 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q58 (Tropic.Pack.spot
     (Nat.pow 35 13)) q59 :); have q70 := (fun (q65 : Tropic.Good q5 true true q8) => have q66 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q65 :); have q67 := (Tropic.Lin.ofGood _ _ false q7 false _ _
     (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 35 3)) q67 :);
     (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q5 q11 2 q7 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q68) 0 q51 q32 :) :);
     have q72 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (heval (cloud z p) (shade z g) - 0) 0)) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 0 _ 35 rfl rfl) q3 :); have q63 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q61 (Tropic.Pack.spot (Nat.pow 35 16)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ q40 _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q63) :); (Tropic.Lin.finish q5 q11 true q8 true
     (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q5 _ 3 q8 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot
     (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 16))))) q64 0 (@Tropic.checked q5 q11 _ 35 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q72) :);
     have q74 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q5 q11 q2 _ (@Tropic.Mag.weak q5 q11 q2 q45 q8 _ (Tropic.spot_intro q5 q11 3 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 0 _ 35 rfl rfl) q73 q44
     (Tropic.Mag.twoMark q5 q2)) _ q54) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ (Tropic.spot_intro q5 q11 1 q10 35 rfl rfl) q76 (Tropic.Step.cmp_link _ q45 _ _ q73 q44) _ q74 q77 :); (Tropic.Mag.finish _ _ q78 :)
   exact byContradiction q79)

variable (z) {I : NSA.Obj.{0}}

set_option maxHeartbeats 4000000 in
def widen (X : z.Land p I) (f : z.Flag p) : z.Land p I :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × Type) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop)) × Atlas.Land
    ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) => ∀ (c : Atlas.Chip ((delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))), @Rack (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact StationField.nf hpb0.fst.fst.fst.fst.fst.fst.fst.snd))) : ∀ (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop)) × Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)), NumberField (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2).K) ρ) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) c.v (((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).J) (Atlas.Chip.P c) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ c => if (delta% (delta% ρ.1).2) c then ⊤ else (delta% ρ.2) c) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop)) (fun ρ => Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2)) (parcel z p I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) I) f) X) (parcel z p I) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q61 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q59 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q57 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
         have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q56 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
         (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
         (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
         (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 i (q4 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (fixed Prop) _ (fun i => Prop) q23 (@Transfer.tr_std q14.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q55 := (fun (q26 : Reidx q14.stage)
         (q27 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run i) (q4 (q14.run (q26.run i)))) → Prop) (q28 : Rep q26.stage f q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
         q2 (q14.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q14) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q31
         (Rep.reidx (Rep.reidx q5 q14) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q7 q14) q26) :); have q34 := (Transfer.Prog.models_push _
         (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q33 (Rep.reidx (Rep.reidx q9 q14) q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
         (maps z) _ (fun i => q15 (q26.run i)) q34 (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q53 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q26.stage I q29) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ q29 q35 q30 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q36 :); have q51 := (fun (q38 : Reidx q26.stage)
         (q39 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q26.run (q38.run i)) (q4 (q14.run (q26.run (q38.run i))))) (q29 (q38.run i))) (q40 : Rep q38.stage X q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q26) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
         Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q26) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run
         (q26.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx
         (Rep.reidx q9 q14) q26) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _
         (@Rep.reidx _ _ _ _ q15 q16 q26) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q29 (q38.run i)) q45 (Rep.reidx q30 q38) :); have q47 := (Transfer.Prog.models_push _
         (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q27 (q38.run i)) q46 (@Rep.reidx _ _ _ f q27 q28 q38) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
         (parcel z p I) _ X _ q39 q47 q40 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q46 :); have q50 := (@Transfer.Prog.fits q38.stage
         ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) × Atlas.Land
         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => (c : Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) → Rack (Atlas.Chip.P c) ρ.1.1.2) (fun ρ c => if ρ.1.2 c then ⊤ else ρ.2 c) (Transfer.Prog.push
         ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Land
         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
         (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) I) f) X) (parcel z p I) (fun i =>
         ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q26.run (q38.run i)))⟩, q4 (q14.run (q26.run (q38.run i)))⟩, q6 (q14.run (q26.run (q38.run i)))⟩, q8 (q14.run (q26.run (q38.run i)))⟩, q15 (q26.run (q38.run i))⟩, q29 (q38.run i)⟩, q27
         (q38.run i)⟩, q39 i⟩) q48 q49 :); (Transfer.doneBase q38.stage _ q50 :) :); (Transfer.discharge _ _ (parcel z p I) _ _ q37 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage (Type 1) Type) q53 :) :);
         (Transfer.discharge _ _ (Flag z p) _ _ q25 q55 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q63 :)
       exact Transfer.doneClose _ _ q65))

lemma le_widen (X : z.Land p I) (f : z.Flag p) : X ≤ z.widen X f := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (X : Atlas.Land (capture_3 p) I) (f : Atlas.Chip
     (capture_3 p) → Prop), Atlas.landLe X fun c => if f c then ⊤ else X c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      let q22 := GermKit.U.standard Type
      let q33 := parcel z p I
      have q120 := fun (q53 : ShelfModel.Stage) => have q118 := (fun (q54 : ShelfModel.Sample → StationField) (q55 : Rep q53 z.k q54) => have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q54
        (@Transfer.Prog.models_empty q53) q55 :); have q116 := (fun (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q53 p q56) => have q114 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q53 z.n q58) =>
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q58 q62 q59 :); have q112 := (fun (q60 : ShelfModel.Sample → ℝ) (q61 : Rep q53 z.bar q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q60 q63 q61 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q64 :); have q111 := (fun (q66 : Reidx q53)
        (q67 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q54 (q66.run i)) p (q58 (q66.run i)) (q60 (q66.run i))) (q68 : Rep q66.stage q19 q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q54 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q55 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run i)) q69
        (Rep.reidx q57 q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q58 (q66.run i)) q70 (Rep.reidx q59 q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q60
        (q66.run i)) q71 (Rep.reidx q61 q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q67 q72 q68 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (chip z p) _ (fun i => Atlas.Chip (q67 i (q56 (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (fixed Prop) _ (fun i => Prop) q75 (@Transfer.tr_std q66.stage Type Prop) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :);
        have q110 := (fun (q78 : Reidx q66.stage) (q79 : (i : ShelfModel.Sample) → Atlas.Chip (q67 (q78.run i) (q56 (q66.run (q78.run i)))) → Prop) (q80 : Rep q78.stage f q79) => have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q54 (q66.run (q78.run i))) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q55 q66) q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run (q78.run i))) q83 (Rep.reidx (Rep.reidx q57 q66) q78) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q58 (q66.run (q78.run i))) q84 (Rep.reidx
        (Rep.reidx q59 q66) q78) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q60 (q66.run (q78.run i))) q85 (Rep.reidx (Rep.reidx q61 q66) q78) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q67 (q78.run i)) q86 (@Rep.reidx _ q18 _ q19 q67 q68 q78) :); have q108 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q78.stage I q81) =>
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ q81 q87 q82 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q88 :); have q107 := (fun (q90 : Reidx q78.stage)
        (q91 : (i : ShelfModel.Sample) → Atlas.Land (q67 (q78.run (q90.run i)) (q56 (q66.run (q78.run (q90.run i))))) (q81 (q90.run i))) (q92 : Rep q90.stage X q91) => have q93 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q66) q78) q90 :);
        have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q66) q78) q90 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q54 (q66.run (q78.run (q90.run i))))
        (@Transfer.Prog.models_empty q90.stage) q94 :); have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q57 q66) q78) q90 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run (q78.run
        (q90.run i)))) q95 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q58 (q66.run (q78.run (q90.run i)))) q97 q93 :); have q99 := (Rep.reidx (Rep.reidx (Rep.reidx q61 q66) q78) q90 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q60 (q66.run (q78.run (q90.run i)))) q98 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q67 (q78.run (q90.run i))) q100 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q67 q68 q78) q90) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q22 _ I _ (fun i => q81 (q90.run i)) q101 (Rep.reidx q82 q90) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q79 (q90.run i)) q102
        (@Rep.reidx _ _ _ f q79 q80 q90) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ X _ q91 q103 q92 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q102 :); have q106 := (@Transfer.Prog.fits q90.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => (c : Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) → Rack (Atlas.Chip.P c) ρ.1.1.2) (fun ρ c => if ρ.1.2 c then ⊤ else ρ.2 c) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) I) f) X) q33 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q54 (q66.run (q78.run (q90.run i)))⟩, q56 (q66.run (q78.run (q90.run i)))⟩, q58 (q66.run (q78.run (q90.run i)))⟩, q60
        (q66.run (q78.run (q90.run i)))⟩, q67 (q78.run (q90.run i))⟩, q81 (q90.run i)⟩, q79 (q90.run i)⟩, q91 i⟩) q104 q105 :); (Transfer.doneBase q90.stage _ q106 :) :); (Transfer.discharge _ _ q33 _ _ q89 q107 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78.stage (Type 1) Type) q108 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q77 q110 :) :); (Transfer.discharge _ _ q18 _ _ q65 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q53 Type ℝ) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℕ) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type Nat.Primes) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 1) StationField) q118 :)
      have q142 := fun (q1 : ShelfModel.Stage) => have q140 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q138 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q136 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q134 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q133 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q23 (Rep.reidx q5 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q24 (Rep.reidx q7 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q25 (Rep.reidx q9 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q131 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage I q20) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q22 _ I _ q20 q27 q21 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q130 := (fun (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Land (q16
        (q30.run i) (q4 (q15.run (q30.run i)))) (q20 (q30.run i))) (q32 : Rep q30.stage X q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q15) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run i))) q34 (Rep.reidx
        (Rep.reidx q5 q15) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q9 q15) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16
        (q30.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q30) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (chip z p) _
        (fun i => Atlas.Chip (q16 (q30.run i) (q4 (q15.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (fixed Prop) _ (fun i => Prop) q40
        (@Transfer.tr_std q30.stage Type Prop) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q129 := (fun (q43 : Reidx q30.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run (q43.run i))
        (q4 (q15.run (q30.run (q43.run i))))) → Prop) (q45 : Rep q43.stage f q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q30.run (q43.run i))))
        (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q30) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q30.run (q43.run i)))) q46 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q15) q30) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q30.run (q43.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q30) q43) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q30.run (q43.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q30) q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q43.run i))) q49 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q30) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q22 _ I _ (fun i => q20 (q30.run (q43.run i))) q50 (Rep.reidx (Rep.reidx q21 q30) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ X _ (fun i => q31 (q43.run i)) q51
        (@Rep.reidx _ q33 _ X q31 q32 q43) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ (@Transfer.Prog.models_push _ _ _ q33 _ X _ _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q44 q51 q45)
        (@Rep.reidx _ q33 _ X q31 q32 q43)) :); have q122 := (@Transfer.Prog.models_push q43.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q22 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) I) X) (widen z X f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q43.run i)))⟩, q4 (q15.run (q30.run (q43.run i)))⟩, q6 (q15.run (q30.run (q43.run i)))⟩, q8
        (q15.run (q30.run (q43.run i)))⟩, q16 (q30.run (q43.run i))⟩, q20 (q30.run (q43.run i))⟩, q31 (q43.run i)⟩) (fun i c => if q44 i c then ⊤ else q31 (q43.run i) c) q52 q121 :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.landLe ρ.1.2 ρ.2) _ _ q122 :); have q127 : (∀ (q124 : ShelfModel.Sample), Atlas.landLe (q31 (q43.run q124)) fun c => if q44 q124 c then ⊤ else q31 (q43.run q124) c) := (fun (q124 : ShelfModel.Sample) => let q125 := (q15.run
        (q30.run (q43.run q124)) :); (@q0 (q2 q125) (q4 q125) (q6 q125) (q8 q125) (q16 (q30.run (q43.run q124))) (q20 (q30.run (q43.run q124))) (q31 (q43.run q124)) (q44 q124) :) :); (Transfer.doneBase q43.stage _
        (Transfer.finish _ _ q123 q127) :) :); (Transfer.discharge _ _ (Flag z p) _ _ q42 q129 :) :); (Transfer.discharge _ _ q33 _ _ q29 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q131 :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q136 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q140 :)
      exact Transfer.doneClose _ _ q142); clear p I le_widen X f; intro capture p capture capture capture I X f); exact fun c => by dsimp; split <;> simp

lemma holds_widen {X : z.Land p I} {f : z.Flag p} {c : z.Cell p} {u : z.vec c I}
    (h : c ∉ f → u ∈ₗ X) :
    u ∈ₗ z.widen X f := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {f : Atlas.Chip (capture_3 p) → Prop} {c : Atlas.Chip (capture_3 p)} {I : Type} {X : Atlas.Land (capture_3 p) I} {u : Atlas.Chip.Vec c I}, (¬f c → Atlas.landHas X u) → Atlas.landHas
     (fun c => if f c then ⊤ else X c) u from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q27 := GermKit.U.standard Type
      let q28 := chip z p
      let q57 := parcel z p I
      have q169 := fun (q102 : ShelfModel.Stage) => have q167 := (fun (q103 : ShelfModel.Sample → StationField) (q104 : Rep q102 z.k q103) => have q111 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q103
        (@Transfer.Prog.models_empty q102) q104 :); have q165 := (fun (q105 : ShelfModel.Sample → Nat.Primes) (q106 : Rep q102 p q105) => have q163 := (fun (q107 : ShelfModel.Sample → ℕ) (q108 : Rep q102 z.n q107) =>
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q107 q111 q108 :); have q161 := (fun (q109 : ShelfModel.Sample → ℝ) (q110 : Rep q102 z.bar q109) => have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q109 q112 q110 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q113 :); have q160 := (fun (q115 : Reidx q102)
        (q116 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q103 (q115.run i)) p (q107 (q115.run i)) (q109 (q115.run i))) (q117 : Rep q115.stage q20 q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q103 (q115.run i)) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q104 q115) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q115.run i)) q118
        (Rep.reidx q106 q115) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q107 (q115.run i)) q119 (Rep.reidx q108 q115) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q109 (q115.run i)) q120 (Rep.reidx q110 q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q116 q121 q117 :);
        have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q116 i (q105 (q115.run i))))
        (@Transfer.Prog.models_empty q115.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed Prop) _ (fun i => Prop) q124 (@Transfer.tr_std q115.stage Type Prop) :);
        have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q159 := (fun (q127 : Reidx q115.stage) (q128 : (i : ShelfModel.Sample) → Atlas.Chip (q116 (q127.run i) (q105 (q115.run (q127.run i)))) → Prop)
        (q129 : Rep q127.stage f q128) => have q132 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q103 (q115.run (q127.run i))) (@Transfer.Prog.models_empty q127.stage) (Rep.reidx
        (Rep.reidx q104 q115) q127) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q115.run (q127.run i))) q132 (Rep.reidx (Rep.reidx q106 q115) q127) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q107 (q115.run (q127.run i))) q133 (Rep.reidx (Rep.reidx q108 q115) q127) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q109 (q115.run (q127.run i))) q134 (Rep.reidx (Rep.reidx q110 q115) q127) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q116
        (q127.run i)) q135 (@Rep.reidx _ q19 _ q20 q116 q117 q127) :); have q157 := (fun (q130 : ShelfModel.Sample → Type) (q131 : Rep q127.stage I q130) => have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q27 _ I _ q130 q136 q131 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q137 :); have q156 := (fun (q139 : Reidx q127.stage) (q140 : (i : ShelfModel.Sample) → Atlas.Land (q116
        (q127.run (q139.run i)) (q105 (q115.run (q127.run (q139.run i))))) (q130 (q139.run i))) (q141 : Rep q139.stage X q140) => have q142 := (Rep.reidx (Rep.reidx (Rep.reidx q108 q115) q127) q139 :); have q143 := (Rep.reidx (Rep.reidx
        (Rep.reidx q104 q115) q127) q139 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q103 (q115.run (q127.run (q139.run i)))) (@Transfer.Prog.models_empty q139.stage) q143 :);
        have q145 := (Rep.reidx (Rep.reidx (Rep.reidx q106 q115) q127) q139 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q115.run (q127.run (q139.run i)))) q144 q145 :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q107 (q115.run (q127.run (q139.run i)))) q146 q142 :); have q148 := (Rep.reidx (Rep.reidx (Rep.reidx q110 q115) q127) q139 :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q109 (q115.run (q127.run (q139.run i)))) q147 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q116 (q127.run (q139.run i))) q149 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q116 q117 q127) q139) :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q27 _ I _ (fun i => q130 (q139.run i)) q150 (Rep.reidx q131 q139) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q128 (q139.run i)) q151
        (@Rep.reidx _ _ _ f q128 q129 q139) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q57 _ X _ q140 q152 q141 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q151 :); have q155 := (@Transfer.Prog.fits q139.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => (c : Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) → Rack (Atlas.Chip.P c) ρ.1.1.2) (fun ρ c => if ρ.1.2 c then ⊤ else ρ.2 c) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q57 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q27 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) f) X) q57 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q103 (q115.run (q127.run (q139.run i)))⟩, q105 (q115.run (q127.run (q139.run i)))⟩, q107 (q115.run (q127.run
        (q139.run i)))⟩, q109 (q115.run (q127.run (q139.run i)))⟩, q116 (q127.run (q139.run i))⟩, q130 (q139.run i)⟩, q128 (q139.run i)⟩, q140 i⟩) q153 q154 :); (Transfer.doneBase q139.stage _ q155 :) :);
        (Transfer.discharge _ _ q57 _ _ q138 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127.stage (Type 1) Type) q157 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q126 q159 :) :);
        (Transfer.discharge _ _ q19 _ _ q114 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 Type ℝ) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 Type ℕ) q163 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 Type Nat.Primes) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 (Type 1) StationField) q167 :)
      have q196 := fun (q1 : ShelfModel.Stage) => have q194 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q192 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q190 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q188 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q187 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q21 (Rep.reidx q6 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q22
        (Rep.reidx q8 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q23 (Rep.reidx q10 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q27 _ q28 _ (fun i => Atlas.Chip (q17 i (q5 (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed Prop) _ (fun i => Prop) q29
        (@Transfer.tr_std q16.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q186 := (fun (q32 : Reidx q16.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q32.run i) (q5
        (q16.run (q32.run i)))) → Prop) (q34 : Rep q32.stage f q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
        (Rep.reidx q3 q16) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q32.run i))) q35 (Rep.reidx (Rep.reidx q6 q16) q32) :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q8 q16) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run i))) q37 (Rep.reidx
        (Rep.reidx q10 q16) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run i)) q38 (@Rep.reidx _ q19 _ q20 q17 q18 q32) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q39 :); have q185 := (fun (q41 : Reidx q32.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q32.run (q41.run i)) (q5 (q16.run (q32.run
        (q41.run i)))))) (q43 : Rep q41.stage c q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q32.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q16) q32) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q32.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q32) q41) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run (q41.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q32) q41) :); have q49 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q16) q32) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run (q41.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run (q41.run i))) q50 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q32) q41) :); have q183 := (fun (q44 : ShelfModel.Sample → Type)
        (q45 : Rep q41.stage I q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ I _ q44 q51 q45 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q52 :); have q182 := (fun
        (q54 : Reidx q41.stage) (q55 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q32.run (q41.run (q54.run i))) (q5 (q16.run (q32.run (q41.run (q54.run i)))))) (q44 (q54.run i))) (q56 : Rep q54.stage X q55) => have q58 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q32) q41) q54 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q32) q41) q54 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q32) q41) q54 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q32.run (q41.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q32.run (q41.run (q54.run i))))) q61 q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run (q41.run
        (q54.run i))))) q62 q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run (q41.run (q54.run i))))) q63 (Rep.reidx q49 q54) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run (q41.run (q54.run i)))) q64 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q32) q41) q54) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q28 _ c _ (fun i => q42 (q54.run i)) q65 (@Rep.reidx _ q28 _ c q42 q43 q54) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ I _
        (fun i => q44 (q54.run i)) q66 (Rep.reidx q45 q54) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q67 :); have q181 := (fun (q69 : Reidx q54.stage)
        (q70 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q42 (q54.run (q69.run i))) (q44 (q54.run (q69.run i)))) (q71 : Rep q69.stage u q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q16.run (q32.run (q41.run (q54.run (q69.run i)))))) (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ _ _ q60 q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run
        (q32.run (q41.run (q54.run (q69.run i)))))) q72 (Rep.reidx q59 q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run (q41.run (q54.run (q69.run i)))))) q73
        (Rep.reidx q58 q69) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run (q41.run (q54.run (q69.run i)))))) q74 (@Rep.reidx _ q11 _ _ _ (Rep.reidx q49 q54) q69) :);
        have q76 := (Rep.reidx (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q32) q41) q54) q69 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run (q41.run (q54.run (q69.run i))))) q75 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q17 (q32.run (q41.run (q54.run (q69.run i)))) (q5 (q16.run (q32.run (q41.run (q54.run (q69.run i))))))))
        (@Transfer.Prog.models_empty q69.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed Prop) _ (fun i => Prop) q79 (@Transfer.tr_std q69.stage Type Prop) :); have q81 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q28 (fixed Prop)) _ f _ (fun i => q33 (q41.run (q54.run (q69.run i)))) q80 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q33 q34 q41) q54) q69) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q28 _ c _ (fun i => q42 (q54.run (q69.run i))) q81 (@Rep.reidx _ q28 _ c _ (@Rep.reidx _ q28 _ c q42 q43 q54) q69) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q28 (fixed Prop) f c) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => q33 (q41.run (q54.run (q69.run i))) (q42 (q54.run (q69.run i))))
        (@Transfer.Prog.models_empty q69.stage) q83 :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ I _ (fun i => q44 (q54.run (q69.run i))) q77
        (Rep.reidx (Rep.reidx q45 q54) q69) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q28 _ c _ (fun i => q42 (q54.run (q69.run i))) q86 (Rep.reidx (@Rep.reidx _ q28 _ c q42 q43 q54) q69) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q57 _ X _ (fun i => q55 (q69.run i)) q87 (Rep.reidx q56 q69) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c I) _ u _ q70 q88 q71 :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q89 :); have q91 := (Transfer.tr_arrow _ (Land.Holds X u) _ _ (Transfer.tr_not
        (c ∈ f) _ q85) q90 :); have q180 := (fun (q92 : Reidx q69.stage) (q93 : ∀ (i : ShelfModel.Sample), ¬q33 (q41.run (q54.run (q69.run (q92.run i)))) (q42 (q54.run (q69.run (q92.run i)))) → Atlas.landHas (q55 (q69.run (q92.run i))) (q70
        (q92.run i))) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q60 q69) q92) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))) q94 (Rep.reidx
        (Rep.reidx q59 q69) q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))) q95 (@Rep.reidx _ _ _ _ _ (Rep.reidx q58 q69) q92) :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))) q96 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (Rep.reidx q49 q54) q69) q92) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run (q41.run (q54.run (q69.run (q92.run i)))))) q97 (@Rep.reidx _ q19 _ q20 _ q76 q92) :);
        have q99 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q54) q69) q92 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ I _ (fun i => q44 (q54.run (q69.run (q92.run i)))) q98 q99 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q28 _ c _ (fun i => q42 (q54.run (q69.run (q92.run i)))) q100 (@Rep.reidx _ q28 _ c _ (Rep.reidx (@Rep.reidx _ q28 _ c q42 q43 q54) q69) q92) :);
        have q170 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q33 q34 q41) q54) q69) q92 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _
        (fun i => q33 (q41.run (q54.run (q69.run (q92.run i))))) q100 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q57 _ X _ (fun i => q55 (q69.run (q92.run i))) q171
        (@Rep.reidx _ q57 _ X _ (Rep.reidx q56 q69) q92) :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q169) _ q172 :); have q174 := (@Transfer.Prog.models_push q92.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q57 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) q28 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q27 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) c) (widen z X f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))⟩, q5 (q16.run (q32.run (q41.run (q54.run (q69.run
        (q92.run i))))))⟩, q7 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))⟩, q9 (q16.run (q32.run (q41.run (q54.run (q69.run (q92.run i))))))⟩, q17 (q32.run (q41.run (q54.run (q69.run (q92.run i)))))⟩, q44 (q54.run (q69.run
        (q92.run i)))⟩, q42 (q54.run (q69.run (q92.run i)))⟩) (fun i c => if q33 (q41.run (q54.run (q69.run (q92.run i)))) c then ⊤ else q55 (q69.run (q92.run i)) c) q101 q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c I) _ u _ (fun i => q70 (q92.run i)) q174 (@Rep.reidx _ _ _ u q70 q71 q92) :); have q176 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q175 :); have q178 := (fun
        (q177 : ShelfModel.Sample) => q0 _ _ _ _ (q93 q177) :); have q179 := (Transfer.finish (Land.Holds (widen z X f) u) _ q176 q178 :); (Transfer.doneBase q92.stage _ q179 :) :); (Transfer.dischargeProof _ _ _ h _ q91 q180 :) :);
        (Transfer.discharge _ _ (vec z c I) _ _ q68 q181 :) :); (Transfer.discharge _ _ q57 _ _ q53 q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q183 :) :);
        (Transfer.discharge _ _ q28 _ _ q40 q185 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q31 q186 :) :); (Transfer.discharge _ _ q19 _ _ q15 q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q188 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q192 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q194 :)
      exact Transfer.doneClose _ _ q196); clear p I holds_widen X f c u h; intro capture p capture capture capture f c I X u h)
  unfold Atlas.landHas; dsimp; split
  · exact Submodule.mem_top
  · exact h ‹_›

private lemma wider_bound (X : z.Land p I) (f : z.Flag p)
    (c : z.Cell p) :
    z.density z.sea (z.widen X f ⊓ z.earth) c ≤
      z.density z.sea (X ⊓ z.earth) c +
        z.density (I := I) z.sea z.earth c * z.shade f c := by
  have h := z.density_nonneg z.sea (X ⊓ z.earth) c
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (X : Atlas.Land (capture_3 p) I) (c : Atlas.Chip (capture_3 p))
     (capture_4 : Type), 0 ≤ Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf X (Atlas.earth (capture_3 p) I)) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) → ∀ (f : Atlas.Chip (capture_3 p) → Prop), Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf (fun c => if f c then ⊤ else X c) (Atlas.earth
     (capture_3 p) I)) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) ≤ Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf X (Atlas.earth
     (capture_3 p) I)) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) + Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.earth
     (capture_3 p) I) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) * if f c then 1 else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q23 := GermKit.U.standard Type
      let q34 := parcel z p I
      let q44 := chip z p
      let q47 := z.L
      let q49 : (Land z p I) := sea z
      let q50 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) q49
      let q51 : (Land z p I) := earth z
      let q52 := X ⊓ q51
      have q53 := @density._proof_1 qi1 z p I q49 q52 c
      let q54 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q44 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q50 q52) c) q11 q53
      let q55 := q54 / Cell.freq c
      have q56 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q55 (area z)
      have q57 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q54 (Cell.freq c)
      let q79 : (Hy ℝ) := hnatCast z.n
      let q80 := NF.dg z.k
      let q81 := hcard q47
      let q82 : (Hy ℝ) := hnatCast q81
      let q83 := q80 * q82
      let q102 := density z q49 q52 c
      let q122 := widen z X f ⊓ q51
      have q123 := @density._proof_1 qi1 z p I q49 q122 c
      let q124 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q44 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q50 q122) c) q11 q123
      let q125 := q124 / Cell.freq c
      have q126 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q125 (area z)
      have q127 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q124 (Cell.freq c)
      have q138 := @instMinLand._proof_1 qi1 z p I (widen z X f) q51
      have q206 := fun (q139 : ShelfModel.Stage) => have q204 := (fun (q140 : ShelfModel.Sample → StationField) (q141 : Rep q139 z.k q140) => have q148 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q140
        (@Transfer.Prog.models_empty q139) q141 :); have q202 := (fun (q142 : ShelfModel.Sample → Nat.Primes) (q143 : Rep q139 p q142) => have q200 := (fun (q144 : ShelfModel.Sample → ℕ) (q145 : Rep q139 z.n q144) =>
        have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q144 q148 q145 :); have q198 := (fun (q146 : ShelfModel.Sample → ℝ) (q147 : Rep q139 z.bar q146) => have q150 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q146 q149 q147 :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q150 :); have q197 := (fun (q152 : Reidx q139)
        (q153 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q140 (q152.run i)) p (q144 (q152.run i)) (q146 (q152.run i))) (q154 : Rep q152.stage q20 q153) => have q155 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q140 (q152.run i)) (@Transfer.Prog.models_empty q152.stage) (Rep.reidx q141 q152) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q142 (q152.run i)) q155
        (Rep.reidx q143 q152) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q144 (q152.run i)) q156 (Rep.reidx q145 q152) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q146 (q152.run i)) q157 (Rep.reidx q147 q152) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q153 q158 q154 :);
        have q160 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q44 _ (fun i => Atlas.Chip (q153 i (q142 (q152.run i))))
        (@Transfer.Prog.models_empty q152.stage) q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ (fixed Prop) _ (fun i => Prop) q161 (@Transfer.tr_std q152.stage Type Prop) :);
        have q163 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q162 :); have q196 := (fun (q164 : Reidx q152.stage) (q165 : (i : ShelfModel.Sample) → Atlas.Chip (q153 (q164.run i) (q142 (q152.run (q164.run i)))) → Prop)
        (q166 : Rep q164.stage f q165) => have q169 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q140 (q152.run (q164.run i))) (@Transfer.Prog.models_empty q164.stage) (Rep.reidx
        (Rep.reidx q141 q152) q164) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q142 (q152.run (q164.run i))) q169 (Rep.reidx (Rep.reidx q143 q152) q164) :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q144 (q152.run (q164.run i))) q170 (Rep.reidx (Rep.reidx q145 q152) q164) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q146 (q152.run (q164.run i))) q171 (Rep.reidx (Rep.reidx q147 q152) q164) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q153
        (q164.run i)) q172 (@Rep.reidx _ q19 _ q20 q153 q154 q164) :); have q194 := (fun (q167 : ShelfModel.Sample → Type) (q168 : Rep q164.stage I q167) => have q174 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ q167 q173 q168 :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q174 :); have q193 := (fun (q176 : Reidx q164.stage) (q177 : (i : ShelfModel.Sample) → Atlas.Land (q153
        (q164.run (q176.run i)) (q142 (q152.run (q164.run (q176.run i))))) (q167 (q176.run i))) (q178 : Rep q176.stage X q177) => have q179 := (Rep.reidx (Rep.reidx (Rep.reidx q145 q152) q164) q176 :); have q180 := (Rep.reidx (Rep.reidx
        (Rep.reidx q141 q152) q164) q176 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q140 (q152.run (q164.run (q176.run i)))) (@Transfer.Prog.models_empty q176.stage) q180 :);
        have q182 := (Rep.reidx (Rep.reidx (Rep.reidx q143 q152) q164) q176 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q142 (q152.run (q164.run (q176.run i)))) q181 q182 :);
        have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q144 (q152.run (q164.run (q176.run i)))) q183 q179 :); have q185 := (Rep.reidx (Rep.reidx (Rep.reidx q147 q152) q164) q176 :);
        have q186 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q146 (q152.run (q164.run (q176.run i)))) q184 q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q153 (q164.run (q176.run i))) q186 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q153 q154 q164) q176) :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ (fun i => q167 (q176.run i)) q187 (Rep.reidx q168 q176) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q165 (q176.run i)) q188
        (@Rep.reidx _ _ _ f q165 q166 q176) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ X _ q177 q189 q178 :); have q191 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q188 :); have q192 := (@Transfer.Prog.fits q176.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => (c : Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) → Rack (Atlas.Chip.P c) ρ.1.1.2) (fun ρ c => if ρ.1.2 c then ⊤ else ρ.2 c) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) f) X) q34 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q140 (q152.run (q164.run (q176.run i)))⟩, q142 (q152.run (q164.run (q176.run i)))⟩, q144 (q152.run (q164.run
        (q176.run i)))⟩, q146 (q152.run (q164.run (q176.run i)))⟩, q153 (q164.run (q176.run i))⟩, q167 (q176.run i)⟩, q165 (q176.run i)⟩, q177 i⟩) q190 q191 :); (Transfer.doneBase q176.stage _ q192 :) :);
        (Transfer.discharge _ _ q34 _ _ q175 q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164.stage (Type 1) Type) q194 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q163 q196 :) :);
        (Transfer.discharge _ _ q19 _ _ q151 q197 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type ℝ) q198 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type ℕ) q200 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type Nat.Primes) q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 (Type 1) StationField) q204 :)
      let q238 := density z q49 q51 c
      let q239 := q238 * shade z f c
      have q248 := @instMulHy._proof_1 ℝ Real.instMul q238 (shade z f c)
      have q249 := @density._proof_1 qi1 z p I q49 q51 c
      let q250 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q44 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 q50 q51) c) q11 q249
      let q251 := q250 / Cell.freq c
      have q252 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q251 (area z)
      have q253 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q250 (Cell.freq c)
      have q260 := @ite_internal q11 (c ∈ f) (propDecidable (c ∈ f)) 1 0
      have q299 := fun (q1 : ShelfModel.Stage) => have q297 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q295 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q293 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q291 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q290 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q24 (Rep.reidx q6 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q25
        (Rep.reidx q8 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q27 q18 :); have q288 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q16.stage I q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ I _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q287 := (fun (q31 : Reidx q16.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Land (q17
        (q31.run i) (q5 (q16.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage X q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q16) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q6 q16) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q8 q16) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q10 q16) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17
        (q31.run i)) q38 (@Rep.reidx _ q19 _ q20 q17 q18 q31) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q39 :); have q286 := (fun (q41 : Reidx q31.stage)
        (q42 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i)))))) (q43 : Rep q41.stage c q42) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage ℝ 0) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q41.run i))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q41) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q41.run i)))) q58 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q16) q31) q41) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q41.run i)))) q59 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q41) :);
        have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q31) q41 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q41.run i)))) q60 q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q41.run i))) q62 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q41) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q41.run i))) q63 (Rep.reidx (Rep.reidx q22 q31) q41) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q64 :);
        have q66 := (@Transfer.Prog.models_push q41.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) q49 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q31.run (q41.run i)))⟩, q5 (q16.run (q31.run (q41.run i)))⟩, q7 (q16.run (q31.run (q41.run i)))⟩, q9 (q16.run (q31.run
        (q41.run i)))⟩, q17 (q31.run (q41.run i))⟩, q21 (q31.run (q41.run i))⟩) (fun i => Atlas.sea (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q64 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ X _ (fun i => q32 (q41.run i)) q64
        (@Rep.reidx _ q34 _ X q32 q33 q41) :); have q69 := (@Transfer.Prog.models_push q41.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) X) q51 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q31.run (q41.run i)))⟩, q5 (q16.run (q31.run (q41.run i)))⟩, q7 (q16.run (q31.run (q41.run i)))⟩, q9 (q16.run (q31.run
        (q41.run i)))⟩, q17 (q31.run (q41.run i))⟩, q21 (q31.run (q41.run i))⟩, q32 (q41.run i)⟩) (fun i => Atlas.earth (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i)))) q68 q67 :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinLand._proof_1 qi1 z p I X q51) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ q52 _ (fun i => Atlas.landInf (q32
        (q41.run i)) (Atlas.earth (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i))))) q66 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q44 _ c _ q42 q71 q43 :); have q73 := (@Transfer.Prog.models_empty q41.stage :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ q54 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i)))) (Atlas.landInf (q32 (q41.run i)) (Atlas.earth (q17 (q31.run (q41.run i)) (q5 (q16.run
        (q31.run (q41.run i))))) (q21 (q31.run (q41.run i))))) (q42 i)) q73 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ q44 _ c _ q42 q63 q43) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q42 i)).b) q75 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q55 _ (fun i => Atlas.len (Atlas.sea (q17
        (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i)))) (Atlas.landInf (q32 (q41.run i)) (Atlas.earth (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i)))))
        (q42 i) / (Atlas.Chip.cell (q42 i)).b) (@Transfer.Prog.models_empty q41.stage) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q77) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run
        (q31.run (q41.run i)))) q73 (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q41) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 z.k) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q80 _
        (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run i)))).K)) q73 q85 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q41.run i)))) q73 (Rep.reidx
        (Rep.reidx (Rep.reidx q8 q16) q31) q41) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q94 :); have q284 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q41.stage q47 q45) =>
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q47 _ q45 q73 q46 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q47) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q81 _ (fun i => Nat.card (q45 i)) q73 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q81) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q82 _
        (fun i => Nat.cast (Nat.card (q45 i))) q86 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q80 q82) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q83 _ (fun i =>
        Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q45 i))) q73 q92 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q79 _ (fun i => Nat.cast (q7 (q16.run (q31.run
        (q41.run i))))) q93 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q83 q79) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ent z) _ (fun i => Nat.cast
        (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q45 i)) * Nat.cast (q7 (q16.run (q31.run (q41.run i))))) q73 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q79 _ (fun i =>
        Nat.cast (q7 (q16.run (q31.run (q41.run i))))) q98 q95 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q79) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _
        (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q45 i)) * Nat.cast (q7 (q16.run (q31.run (q41.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run i))))) q78 q100 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q102 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i)))) (Atlas.landInf (q32 (q41.run i))
        (Atlas.earth (q17 (q31.run (q41.run i)) (q5 (q16.run (q31.run (q41.run i))))) (q21 (q31.run (q41.run i))))) (q42 i) / (Atlas.Chip.cell (q42 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run i)))).K) * Nat.cast
        (Nat.card (q45 i)) * Nat.cast (q7 (q16.run (q31.run (q41.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run i)))))) q48 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q101) :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q103 :); have q283 := (fun (q105 : Reidx q41.stage) (q106 : ∀ (i : ShelfModel.Sample), 0 ≤ Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run i))) (q5 (q16.run (q31.run (q41.run (q105.run i)))))) (q21 (q31.run
        (q41.run (q105.run i))))) (Atlas.landInf (q32 (q41.run (q105.run i))) (Atlas.earth (q17 (q31.run (q41.run (q105.run i))) (q5 (q16.run (q31.run (q41.run (q105.run i)))))) (q21 (q31.run (q41.run (q105.run i)))))) (q42
        (q105.run i)) / (Atlas.Chip.cell (q42 (q105.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run i))))).K) * Nat.cast (Nat.card (q45 (q105.run i))) * Nat.cast (q7 (q16.run (q31.run (q41.run
        (q105.run i))))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run i))))))) => have q107 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q31) q41) q105 :); have q108 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q16) q31) q41) q105 :); have q109 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q31) q41) q105 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run
        (q41.run (q105.run i))))) (@Transfer.Prog.models_empty q105.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q41.run (q105.run i))))) q110 q108 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q41.run (q105.run i))))) q111 q107 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9
        (q16.run (q31.run (q41.run (q105.run i))))) q112 (Rep.reidx q61 q105) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q31.run (q41.run
        (q105.run i)))) q113 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q41) q105) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q44 _ (fun i => Atlas.Chip (q17 (q31.run (q41.run (q105.run i))) (q5 (q16.run (q31.run (q41.run (q105.run i))))))) (@Transfer.Prog.models_empty q105.stage) q115 :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ (fixed Prop) _ (fun i => Prop) q116 (@Transfer.tr_std q105.stage Type Prop) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q117 :);
        have q134 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q41) q105 :); have q282 := (fun (q119 : Reidx q105.stage) (q120 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run
        (q41.run (q105.run (q119.run i))))))) → Prop) (q121 : Rep q119.stage f q120) => have q128 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))
        (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ q4 _ _ _ q109 q119) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) q128
        (Rep.reidx q108 q119) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) q129 (Rep.reidx q107 q119) :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) q130 (@Rep.reidx _ q11 _ _ _ (Rep.reidx q61 q105) q119) :); have q132 := (Rep.reidx
        (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q31) q41) q105) q119 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i =>
        q17 (q31.run (q41.run (q105.run (q119.run i))))) q131 q132 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ I _ (fun i => q21 (q31.run (q41.run (q105.run (q119.run i))))) q133 (Rep.reidx q134 q119) :);
        have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q135 :); have q137 := (@Transfer.Prog.models_push q119.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) q49 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q5 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q7 (q16.run
        (q31.run (q41.run (q105.run (q119.run i)))))⟩, q9 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q17 (q31.run (q41.run (q105.run (q119.run i))))⟩, q21 (q31.run (q41.run (q105.run (q119.run i))))⟩) (fun i => Atlas.sea (q17
        (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) q135 q136 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ q120 q135 q121 :); have q208 := (Rep.reidx (@Rep.reidx _ q34 _ X _ (@Rep.reidx _ q34 _ X q32 q33 q41) q105) q119 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ X _ (fun i => q32 (q41.run (q105.run (q119.run i)))) q207 q208 :); have q210 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q206) _ q209 :);
        have q211 := (@Transfer.Prog.models_push q119.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) (widen z X f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q5 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q7
        (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q9 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q17 (q31.run (q41.run (q105.run (q119.run i))))⟩, q21 (q31.run (q41.run (q105.run (q119.run i))))⟩) (fun i c =>
        if q120 i c then ⊤ else q32 (q41.run (q105.run (q119.run i))) c) q135 q210 :); have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q135 :); have q213 := (@Transfer.Prog.models_push q119.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q23 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) I) (widen z X f)) q51 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q5 (q16.run (q31.run (q41.run (q105.run
        (q119.run i)))))⟩, q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q9 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))⟩, q17 (q31.run (q41.run (q105.run (q119.run i))))⟩, q21 (q31.run (q41.run (q105.run
        (q119.run i))))⟩, fun c => if q120 i c then ⊤ else q32 (q41.run (q105.run (q119.run i))) c⟩) (fun i => Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21
        (q31.run (q41.run (q105.run (q119.run i)))))) q211 q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ q122 _ (fun i => Atlas.landInf (fun c => if q120 i c then ⊤ else q32
        (q41.run (q105.run (q119.run i))) c) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) q137
        (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q213) :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q44 _ c _ (fun i => q42 (q105.run (q119.run i))) q214 (@Rep.reidx _ q44 _ c _
        (@Rep.reidx _ q44 _ c q42 q43 q105) q119) :); have q216 := (@Transfer.Prog.models_empty q119.stage :); have q217 := (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q215 :); have q218 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ q124 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.landInf (fun c =>
        if q120 i c then ⊤ else q32 (q41.run (q105.run (q119.run i))) c) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run
        (q119.run i))))))) (q42 (q105.run (q119.run i)))) q216 q217 :); have q219 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ q44 _ c _ _ q133 (@Rep.reidx _ q44 _ c _
        (@Rep.reidx _ q44 _ c q42 q43 q105) q119)) :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b) q218 q219 :);
        have q221 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q125 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run
        (q105.run (q119.run i)))))) (Atlas.landInf (fun c => if q120 i c then ⊤ else q32 (q41.run (q105.run (q119.run i))) c) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run
        (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b) (@Transfer.Prog.models_empty q119.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q220) :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 z.k) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ q216 (@Rep.reidx _ q4 _ _ _ q109 q119)) :);
        have q223 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q80 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K)) q216 q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ q47 _ (fun i => q45 (q105.run (q119.run i))) q216 (Rep.reidx (Rep.reidx q46 q105) q119) :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q47) _ q224 :); have q226 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q81 _ (fun i => Nat.card (q45 (q105.run (q119.run i)))) q216 q225 :); have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q81) _ q226 :);
        have q228 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q82 _ (fun i => Nat.cast (Nat.card (q45 (q105.run (q119.run i))))) q223 q227 :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q80 q82) _ q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q83 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast
        (Nat.card (q45 (q105.run (q119.run i))))) q216 q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q79 _ (fun i => Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) q230
        (@Transfer.Prog.rep_read _ _ _ _ _ q11 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q216 (Rep.reidx q107 q119))) :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q83 q79) _ q231 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run
        (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) q216 q232 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q79 _
        (fun i => Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) q233 (@Transfer.Prog.rep_read _ _ _ _ _ q11 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q216
        (Rep.reidx q107 q119))) :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q79) _ q234 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast
        (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run
        (q31.run (q41.run (q105.run (q119.run i))))))) q221 q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (density z q49 q122 c) _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5
        (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.landInf (fun c => if q120 i c then ⊤ else q32 (q41.run (q105.run (q119.run i))) c) (Atlas.earth (q17 (q31.run (q41.run
        (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b / (Nat.cast
        (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run
        (q31.run (q41.run (q105.run (q119.run i)))))))) (@Transfer.Prog.models_empty q119.stage) (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q236) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ q52 _ (fun i => Atlas.landInf (q32 (q41.run (q105.run (q119.run i)))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))))
        (q21 (q31.run (q41.run (q105.run (q119.run i))))))) q137 (@Transfer.Prog.rep_read _ _ _ _ _ q34 (@instMinLand._proof_1 qi1 z p I X q51) _ (@Transfer.Prog.models_push _ _ _ q34 _ q51 _ _
        (@Transfer.Prog.models_push _ _ _ q34 _ X _ _ q135 q208) q212)) :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q44 _ c _ (fun i => q42 (q105.run (q119.run i))) q240
        (@Rep.reidx _ q44 _ c _ (@Rep.reidx _ q44 _ c q42 q43 q105) q119) :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q54 _ (fun i => Atlas.len (Atlas.sea
        (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.landInf (q32 (q41.run (q105.run (q119.run i)))) (Atlas.earth (q17
        (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) (q42 (q105.run (q119.run i)))) q216 q242 :);
        have q244 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b) q243 q219 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q55 _ (fun i =>
        Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.landInf (q32 (q41.run (q105.run
        (q119.run i)))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) (q42 (q105.run
        (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b) q216 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q244) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ
        (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run (q31.run (q41.run
        (q105.run (q119.run i))))))) q245 q235 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q102 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run
        (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.landInf (q32 (q41.run (q105.run (q119.run i)))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run
        (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run
        (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))))) q216
        (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q246) :); have q254 := (Transfer.Prog.rep_read _ _ _ _ _ q249 _ (@Transfer.Prog.models_push _ _ _ q44 _ c _ _ (@Transfer.Prog.models_push _ _ _ q34 q50 q51 _ _ q137 q212)
        (@Rep.reidx _ q44 _ c _ (@Rep.reidx _ q44 _ c q42 q43 q105) q119)) :); have q255 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q250 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run
        (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21
        (q31.run (q41.run (q105.run (q119.run i)))))) (q42 (q105.run (q119.run i)))) q216 q254 :); have q256 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q42 (q105.run
        (q119.run i)))).b) q255 q219 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q251 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run
        (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run
        (q119.run i)))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b) q216 (Transfer.Prog.rep_read _ _ _ _ _ q253 _ q256) :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _
        (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast
        (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) q257 q235 :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q238 _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5
        (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))))
        (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run
        (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))))) q216
        (Transfer.Prog.rep_read _ _ _ _ _ q252 _ q258) :); have q261 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q11 _ (fun i => ℝ) q216 (@Transfer.tr_std q119.stage Type ℝ) :); have q262 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q23 _ q44 _ (fun i => Atlas.Chip (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))))) q216 (@Transfer.Prog.rep_readType _ _ _ _ _ q133) :);
        have q263 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ (fixed Prop) _ (fun i => Prop) q262 (@Transfer.tr_std q119.stage Type Prop) :); have q264 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q44
        (fixed Prop)) _ f _ q120 q263 q121 :); have q265 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q44 _ c _ (fun i => q42 (q105.run (q119.run i))) q264 (@Rep.reidx _ q44 _ c _ (@Rep.reidx _ q44 _ c q42 q43 q105) q119) :);
        have q266 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q44 (fixed Prop) f c) _ q265 :); have q267 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => q120 i (q42 (q105.run
        (q119.run i)))) q216 q266 :); have q268 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (c ∈ f)) _ (fun i => q120 i (q42 (q105.run
        (q119.run i)))) q261 (Transfer.rep_truthData (c ∈ f) _ q268) :); have q270 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q11 _ 1 _ (fun i => 1) q269 (@Transfer.tr_std q119.stage ℝ 1) :); have q271 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q11 _ 0 _ (fun i => 0) q270 (@Transfer.tr_std q119.stage ℝ 0) :); have q272 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q11 (truthData (c ∈ f)) 1 0) _ q271 :); have q273 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q11 _ (shade z f c) _ (fun i => if q120 i (q42 (q105.run (q119.run i))) then 1 else 0) q259 (Transfer.rep_rewrite _ _ _ q260 _ _ q272) :); have q274 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q239 _ (fun i =>
        Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.earth (q17 (q31.run (q41.run (q105.run
        (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b / (Nat.cast
        (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run
        (q31.run (q41.run (q105.run (q119.run i))))))) * if q120 i (q42 (q105.run (q119.run i))) then 1 else 0) q247 (Transfer.Prog.rep_read _ _ _ _ _ q248 _ q273) :); have q275 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd q102 q239) _ q274 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (q102 + q239) _ (fun i => Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run
        (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.landInf (q32 (q41.run (q105.run (q119.run i)))) (Atlas.earth (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run
        (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i))))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run (q119.run i)))).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run
        (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run
        (q119.run i))))))) + Atlas.len (Atlas.sea (q17 (q31.run (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (Atlas.earth (q17 (q31.run
        (q41.run (q105.run (q119.run i)))) (q5 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) (q21 (q31.run (q41.run (q105.run (q119.run i)))))) (q42 (q105.run (q119.run i))) / (Atlas.Chip.cell (q42 (q105.run
        (q119.run i)))).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q31.run (q41.run (q105.run (q119.run i)))))).K) * Nat.cast (Nat.card (q45 (q105.run (q119.run i)))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run
        (q119.run i)))))) * Nat.cast (q7 (q16.run (q31.run (q41.run (q105.run (q119.run i))))))) * if q120 i (q42 (q105.run (q119.run i))) then 1 else 0) q237 q275 :); have q277 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q276 :); have q280 := (fun (q278 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ (q106 (q119.run q278)) (q120 q278) :); (Transfer.doneBase q119.stage _ (Transfer.finish _ _ q277 q280) :) :); (Transfer.discharge _ _
        (Flag z p) _ _ q118 q282 :) :); (Transfer.dischargeProof _ _ _ h _ q104 q283 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q284 :) :); (Transfer.discharge _ _ q44 _ _ q40 q286 :) :);
        (Transfer.discharge _ _ q34 _ _ q30 q287 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q288 :) :); (Transfer.discharge _ _ q19 _ _ q15 q290 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q291 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q293 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q295 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q297 :)
      exact Transfer.doneClose _ _ q299); clear p I wider_bound X f c h; intro capture p capture capture capture I X c capture h f)
  simp only [Atlas.len,Pi.inf_apply]
  split
  · rw [top_inf_eq,mul_one]; exact le_add_of_nonneg_left h
  · simp

set_option maxHeartbeats 4000000 in
lemma dry_widen [HFinite I] (_hp : z.Has p) (mi : z.G.Mod (z.multiple I))
    {f : z.Flag p} (h : z.Dry f) (X : z.Land p I) :
    z.vol z.sea (z.widen X f ⊓ z.earth) ≤ₐ[z.G.v] z.vol z.sea (X ⊓ z.earth) := by
  obtain ⟨w,k⟩ : ∃ w : z.Cell p, ∀ c : z.Cell p, z.density (I := I) z.sea z.earth c ≤
      z.density (I := I) z.sea z.earth w := by
    (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} (capture_4 : Type), ∃ w, ∀ (c : Atlas.Chip
       (capture_3 p)), Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.earth (capture_3 p) I) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
       (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) ≤ Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.earth (capture_3 p) I) w / (Atlas.Chip.cell w).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
       (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q4 := z.k
        let q9 := z.toSettings
        let q12 := fixed ℝ
        let q44 : (Land z p I) := sea z
        let q45 : (Land z p I) := earth z
        let q46 := Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ =>
          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
          Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (parcel z p I) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
          (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) p) q9.n) q9.bar) (maps z)) I) q44) q45
        let q70 : (Hy ℝ) := hnatCast q9.n
        let q71 := hcard q9.L
        let q72 : (Hy ℝ) := hnatCast q71
        let q73 := NF.dg q4 * q72
        have q74 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q4) q72
        have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q123 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q121 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q9.n q7) => have q14 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q9.n _ q7 q13 q8 :); have q119 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 q9.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q9.bar _ q10 q14 q11 :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q118 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q7
          (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
          (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q17.run i)) q24 (Rep.reidx q6 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9.n _
          (fun i => q7 (q17.run i)) q25 (Rep.reidx q8 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q9.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q18 q27 q19 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q28 :); have q116 := (fun
          (q20 : ShelfModel.Sample → Type) (q21 : Rep q17.stage I q20) => have q114 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q17.stage q9.L q22) =>
          have q108 : (∀ (q30 : Cell z p) (q31 : Reidx q17.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run i) (q5 (q17.run (q31.run i))))), Rep q31.stage q30 q32 → Transfer.Tr q31.stage (∀ (x : Obj.El
            (chip z p)), density z q44 q45 x ≤ density z q44 q45 q30) fun i => ∀ (y : Atlas.Chip (q18 (q31.run i) (q5 (q17.run (q31.run i))))), Atlas.len (Atlas.sea (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i)))
            (Atlas.earth (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i))) y / (Atlas.Chip.cell y).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run i))).K) * Nat.cast (Nat.card (q22 (q31.run i))) * Nat.cast (q7 (q17.run
            (q31.run i))) * Nat.cast (q7 (q17.run (q31.run i)))) ≤ Atlas.len (Atlas.sea (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i))) (Atlas.earth (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i)))
            (q32 i) / (Atlas.Chip.cell (q32 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run i))).K) * Nat.cast (Nat.card (q22 (q31.run i))) * Nat.cast (q7 (q17.run (q31.run i))) * Nat.cast (q7 (q17.run (q31.run i))))) := (fun
          (q30 : Cell z p) (q31 : Reidx q17.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run i) (q5 (q17.run (q31.run i))))) (q33 : Rep q31.stage q30 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ z.k _ (fun i => q2 (q17.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
          q5 (q17.run (q31.run i))) q34 (Rep.reidx (Rep.reidx q6 q17) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9.n _ (fun i => q7 (q17.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q8 q17) q31) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q9.bar _ (fun i => q10 (q17.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q11 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q18 (q31.run i)) q37 (@Rep.reidx _ _ _ _ q18 q19 q31) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
          (ρ.2 ρ.1.1.1.2)) _ _ q38 :); have q93 := (@density._proof_1 qi1 z p I q44 q45 q30 :); let q94 := (Transfer.Prog.read
          ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) q46 q30) q12 q93 :); let q95 := (q94 / Cell.freq q30 :); have q96 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q95 (area z) :);
          have q97 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q94 (Cell.freq q30) :); have q106 : (∀ (q40 : Cell z p) (q41 : Reidx q31.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q31.run (q41.run i))))
                                                                                                   (p := q5 (q17.run (q31.run (q41.run i)))) (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i)))))), Rep q41.stage (α := fun
                                                                                                   (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q31.run (q41.run i)))) (p := q5 (q17.run (q31.run (q41.run i)))) (q18 (q31.run
                                                                                                   (q41.run i)) (q5 (q17.run (q31.run (q41.run i)))))) q40 q42 → Transfer.Tr q41.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun
                                                                                                   (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun
                                                                                                   (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q12 (Transfer.Prog.push Unit (fun
                                                                                                   (ρ : Unit) => ℝ) q12 Transfer.Prog.empty (density z q44 q45 q40)) (density z q44 q45 q30))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ)
                                                                                                   (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                                   (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q20 (q31.run (q41.run i))) (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run
                                                                                                   (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20
                                                                                                   (q31.run (q41.run i)))) (q42 i) / (Atlas.Chip.cell (q42 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
                                                                                                   (q41.run i)))).K)) (Nat.cast (Nat.card (q22 (q31.run (q41.run i))))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run
                                                                                                   (q31.run (q41.run i))))))) (Atlas.len (k₀ := q2 (q17.run (q31.run (q41.run i)))) (I := q20 (q31.run (q41.run i))) (Atlas.sea (q18 (q31.run
                                                                                                   (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run
                                                                                                   (q41.run i))))) (q20 (q31.run (q41.run i)))) (q32 (q41.run i)) / (Atlas.Chip.cell (k₀ := q2 (q17.run (q31.run (q41.run i)))) (q32
                                                                                                   (q41.run i))).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K)) (Nat.cast (Nat.card (q22 (q31.run
                                                                                                   (q41.run i))))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))))))) : ℝ) (Sigma.snd (β := fun
                                                                                                   (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q20
                                                                                                   (q31.run (q41.run i))) (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth
                                                                                                   (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q42 i) / (Atlas.Chip.cell
                                                                                                   (q42 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K)) (Nat.cast (Nat.card (q22 (q31.run
                                                                                                   (q41.run i))))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i))))))) (Atlas.len (k₀ := q2
                                                                                                   (q17.run (q31.run (q41.run i)))) (I := q20 (q31.run (q41.run i))) (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i)))))
                                                                                                   (q20 (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q32
                                                                                                   (q41.run i)) / (Atlas.Chip.cell (k₀ := q2 (q17.run (q31.run (q41.run i)))) (q32 (q41.run i))).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                                                                   (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K)) (Nat.cast (Nat.card (q22 (q31.run (q41.run i))))) * Nat.cast (q7 (q17.run (q31.run
                                                                                                   (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i))))))) : ℝ)) := (fun (q40 : Cell z p) (q41 : Reidx q31.stage)
          (q42 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i)))))) (q43 : Rep q41.stage q40 q42) => have q47 := (@density._proof_1 qi1 z p I q44 q45 q40 :); let q48 := (Transfer.Prog.read
          ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) q46 q40) q12 q47 :); let q49 := (q48 / Cell.freq q40 :); have q50 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q49 (area z) :);
          have q51 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q48 (Cell.freq q40) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q17.run (q31.run (q41.run i))))
          (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q41) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q17.run (q31.run (q41.run i)))) q52
          (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q31) q41) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9.n _ (fun i => q7 (q17.run (q31.run (q41.run i)))) q53 (Rep.reidx (Rep.reidx
          (Rep.reidx q8 q17) q31) q41) :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q31) q41 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q9.bar _ (fun i => q10 (q17.run (q31.run (q41.run i)))) q54 q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q18 (q31.run (q41.run i))) q56 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q18 q19 q31) q41) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20 (q31.run (q41.run i))) q57 (Rep.reidx (Rep.reidx q21 q31) q41) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
          (@sea._proof_1 qi1 z p I) _ q58 :); have q60 := (@Transfer.Prog.models_push q41.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
          (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (parcel z p I) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
          (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) p) q9.n) q9.bar) (maps z)) I) q44 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q31.run (q41.run i)))⟩, q5
          (q17.run (q31.run (q41.run i)))⟩, q7 (q17.run (q31.run (q41.run i)))⟩, q10 (q17.run (q31.run (q41.run i)))⟩, q18 (q31.run (q41.run i))⟩, q20 (q31.run (q41.run i))⟩) (fun i => Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run
          (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) q58 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q58 :); have q62 := (@Transfer.Prog.models_push q41.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p I) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (parcel z p I) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
          (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) p) q9.n) q9.bar) (maps z)) I) q44) q45 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q31.run
          (q41.run i)))⟩, q5 (q17.run (q31.run (q41.run i)))⟩, q7 (q17.run (q31.run (q41.run i)))⟩, q10 (q17.run (q31.run (q41.run i)))⟩, q18 (q31.run (q41.run i))⟩, q20 (q31.run (q41.run i))⟩, Atlas.sea (q18 (q31.run (q41.run i)) (q5
          (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))⟩) (fun i => Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) q60 q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ q40 _ q42 q62 q43 :); have q64 := (@Transfer.Prog.models_empty q41.stage :);
          have q65 := (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q48 _ (fun i => Atlas.len (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20
          (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q42 i)) q64 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Cell.freq._proof_1 qi1 z p q40) _ (@Transfer.Prog.models_push _ _ _ _ _ q40 _ q42 q57 q43) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q40) _ (fun i => (Atlas.Chip.cell (q42 i)).b) q66 q67 :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q49 _ (fun i => Atlas.len (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i))
          (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q42 i) / (Atlas.Chip.cell (q42 i)).b) (@Transfer.Prog.models_empty q41.stage) (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q68) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q17.run (q31.run (q41.run i)))) q64 (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q41) :);
          have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q4) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
          (q41.run i)))).K)) q64 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9.L _ (fun i => q22 (q31.run (q41.run i))) q64 (Rep.reidx (Rep.reidx q23 q31) q41) :);
          have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q9.L) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q71 _ (fun i => Nat.card (q22 (q31.run (q41.run i)))) q64 q79 :);
          have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q71) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q72 _ (fun i => Nat.cast (Nat.card (q22 (q31.run
          (q41.run i))))) q77 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q73 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q22 (q31.run (q41.run i))))) q64
          (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q82) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9.n _ (fun i => q7 (q17.run (q31.run (q41.run i)))) q64 (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q31) q41) :);
          have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9.n) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q70 _ (fun i => Nat.cast (q7 (q17.run (q31.run
          (q41.run i))))) q83 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q73 q70) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast
          (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q22 (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i))))) q64 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ q70 _ (fun i => Nat.cast (q7 (q17.run (q31.run (q41.run i))))) q88 q85 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q70) _ q89 :); have q91 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q22 (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run
          (q31.run (q41.run i))))) q69 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z q44 q45 q40) _ (fun i => Atlas.len (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20
          (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q42 i) / (Atlas.Chip.cell (q42 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run
          (q41.run i)))).K) * Nat.cast (Nat.card (q22 (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q91) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ q93 _ (@Transfer.Prog.models_push _ _ _ _ q46 q30 _ _ q62 (@Rep.reidx _ _ _ q30 q32 q33 q41)) :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q94 _ (fun i => Atlas.len (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i))
          (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q32 (q41.run i))) q64 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q30) _ (@Transfer.Prog.models_push _ _ _ _ _ q30 _ _ q57
          (@Rep.reidx _ _ _ q30 q32 q33 q41)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q30) _ (fun i => (Atlas.Chip.cell (q32 (q41.run i))).b) q99 q100 :); have q102 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ q95 _ (fun i => Atlas.len (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i)))))
          (q20 (q31.run (q41.run i)))) (q32 (q41.run i)) / (Atlas.Chip.cell (q32 (q41.run i))).b) q64 (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q101) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i =>
          Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K) * Nat.cast (Nat.card (q22 (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i))))) q102 q90 :);
          have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z q44 q45 q30) _ (fun i => Atlas.len (Atlas.sea (q18 (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (Atlas.earth (q18
          (q31.run (q41.run i)) (q5 (q17.run (q31.run (q41.run i))))) (q20 (q31.run (q41.run i)))) (q32 (q41.run i)) / (Atlas.Chip.cell (q32 (q41.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q41.run i)))).K) * Nat.cast
          (Nat.card (q22 (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))) * Nat.cast (q7 (q17.run (q31.run (q41.run i)))))) q92 (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q103) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q104 :) :); (@Transfer.tr_all q31.stage (chip z p) (fun i => Atlas.Chip (q18 (q31.run i) (q5 (q17.run (q31.run i))))) (fun c => density z q44 q45 c ≤ density z q44 q45 q30) (fun i c => Atlas.len (Atlas.sea (q18
          (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i))) (Atlas.earth (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i))) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q31.run i))).K) * Nat.cast (Nat.card (q22 (q31.run i))) * Nat.cast (q7 (q17.run (q31.run i))) * Nat.cast (q7 (q17.run (q31.run i)))) ≤ Atlas.len (Atlas.sea (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i)))
          (Atlas.earth (q18 (q31.run i) (q5 (q17.run (q31.run i)))) (q20 (q31.run i))) (q32 i) / (Atlas.Chip.cell (q32 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run i))).K) * Nat.cast (Nat.card (q22 (q31.run i))) * Nat.cast (q7
          (q17.run (q31.run i))) * Nat.cast (q7 (q17.run (q31.run i))))) q39 q106 :) :); have q109 := (Transfer.tr_ex (chip z p) _ (fun w => ∀ (c : Cell z p), density z q44 q45 c ≤ density z q44 q45 w) (fun i w => ∀ (c : Atlas.Chip (q18 i
          (q5 (q17.run i)))), Atlas.len (Atlas.sea (q18 i (q5 (q17.run i))) (q20 i)) (Atlas.earth (q18 i (q5 (q17.run i))) (q20 i)) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run i)).K) * Nat.cast (Nat.card
          (q22 i)) * Nat.cast (q7 (q17.run i)) * Nat.cast (q7 (q17.run i))) ≤ Atlas.len (Atlas.sea (q18 i (q5 (q17.run i))) (q20 i)) (Atlas.earth (q18 i (q5 (q17.run i))) (q20 i)) w / (Atlas.Chip.cell w).b / (Nat.cast (Module.finrank ℚ (q2
          (q17.run i)).K) * Nat.cast (Nat.card (q22 i)) * Nat.cast (q7 (q17.run i)) * Nat.cast (q7 (q17.run i)))) q29 q108 :); have q112 := (fun (q110 : ShelfModel.Sample) => @q0 (q2 (q17.run q110)) (q5 (q17.run q110)) (q7 (q17.run q110))
          (q10 (q17.run q110)) (q18 q110) (q20 q110) (q22 q110) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q109 q112) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q114 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q116 :) :); (Transfer.discharge _ _ (atlases z) _ _ q16 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q119 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q123 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q125 :)
        exact Transfer.doneClose _ _ q127); rename_i qc0; clear p I dry_widen qc0 _hp mi f h X; intro capture p capture capture capture I capture); exact Finite.exists_max _
  let M := z.density (I := I) z.sea z.earth w
  have m : z.G.Mod M := by
    unfold M; rw [density_all]; (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q2 := z.toSettings
                                 let q3 := runs z (countMaster z p)
                                 let q4 := multiple z I * q3
                                 have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                 let q6 := Cell.height w (ieval (rhythm z 8) w)
                                 let q7 := q4 * q6
                                 have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                 let q10 := q2.bar
                                 let q11 := Tropic.Step.one q9
                                 have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q10 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                 have q13 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q10 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                 let q14 := Scale.v q2.G
                                 let q15 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q14 (Scale.v q2.r)) (Scale.v q2.h)
                                 let q16 := wideMaster z / HPrime.log p
                                 have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q18 := Tropic.Op.inv q9 2
                                 let q19 := q10 ^ 2
                                 let q20 := q6 - 2 * q10
                                 let q21 : (Tropic.Basis q9) := { base := 33, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q7) (Tropic.fork q9 2 (fun h => multiple z I)
                                                                    (Tropic.fork q9 3 (fun h => q3) fun h => q4))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q6) fun h => q3 - q16) (Tropic.fork q9 7 (fun h => q10) (Tropic.fork q9 8
                                                                    (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q9 (Scale.v q2.h))))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q14) fun h =>
                                   Tropic.Step.cost q9 q14) (Tropic.fork q9 12 (fun h => q16) (Tropic.fork q9 13 (fun h => q18) fun h => 1 / 2))) (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => Tropic.Op.sub q9 (1 / 2) (HPrime.log p))
                                   (Tropic.fork q9 16 (fun h => HPrime.log p) fun h => q19)) (Tropic.fork q9 18 (fun h => Tropic.Op.inv q9 (HPrime.log p)) (Tropic.fork q9 19 (fun h => 2 * q10) fun h => q20)))) }
                                 have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl)
                                 have q23 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q22)
                                 have q24 := Tropic.spot_intro q9 q21 2 (multiple z I) 33 rfl rfl
                                 let q32 := Tropic.Step.two q9
                                 have q33 := Tropic.spot_intro q9 q21 16 (HPrime.log p) 33 rfl rfl
                                 have q34 := Tropic.spot_intro q9 q21 18 (Tropic.Op.inv q9 (HPrime.log p)) 33 rfl rfl
                                 have q36 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q11 2) (Tropic.Op.oneRow q9)
                                 have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q21 14 (1 / 2) 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 13 q18 33 rfl rfl) _ _ q36
                                 have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 15 _ 33 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro q9 q21 14 (1 / 2) 33 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                                 have q39 := Tropic.spot_intro q9 q21 15 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 33 rfl rfl
                                 have q40 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                 have q43 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                 have q45 := fun (q35 : ¬Tropic.Promo q9 true q18 (HPrime.log p)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q35)
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q39 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q38) _ q41 :);
                                   (Tropic.Lin.finish q9 q21 true q18 true (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q9 q21 13 q18 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 33 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
                                      (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 33 15))))) q42 0 (@Tropic.checked q9 q21 _ 33 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q43) :)
                                 have q46 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q45)
                                 have q49 := fun (q47 : Tropic.Good q9 false false q18) => Tropic.Op.scalePos _ _ _ _ q43 (Tropic.Step.of_zero _ _ true q47)
                                 have q50 := Tropic.Mag.ofInv _ _ _ _ q33 _ _ q34 rfl (Tropic.Step.cmp_link _ q32 _ _ q46 q49)
                                 have q51 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q50)
                                 have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q21 q15 _ (@Tropic.Mag.ofPow q9 q21 q10 _ (@Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) q19 _ (@Tropic.spot_intro q9 q21 17 q19 33 rfl rfl) 2 rfl
                                   (Tropic.Step.cmp_z _ _ _ _ q12))) _ q51
                                 have q56 := fun (q54 : Tropic.Good q9 false false q19) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q10 q19 1 rfl) q54)
                                 have q59 := fun (q57 : Tropic.Good q9 false false (Tropic.Op.inv q9 (HPrime.log p))) => Tropic.Step.cmp_link _ q32 _ _ q46 q49 (@Iff.mp _ _ (@Tropic.Step.inv_good q9 _ _ rfl _ _) q57)
                                 have q60 := Tropic.Step.prod_nz q9 q19 (Tropic.Op.inv q9 (HPrime.log p)) q16 (Tropic.Op.divRow q9 q19 (HPrime.log p)) q56 q59
                                 have q61 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q21 17 q19 33 rfl rfl) _ _ q34 _ _ (Tropic.spot_intro q9 q21 12 q16 33 rfl rfl) (Tropic.Op.divRow q9 q19 (HPrime.log p)) q60
                                 have q66 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q15 _ _ (@Tropic.Mag.rootMark q9 q15))
                                 have q68 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q15 _ _ (@Tropic.Mag.rootMark q9 q15))
                                 have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q12) q68
                                 have q78 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q11 q20) (@Iff.refl _) (@beats_full qi1 z p w)
                                 have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 19 (2 * q10) 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) (Tropic.Op.subRow q9 q6
                                   (2 * q10))
                                 have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.rscale q9 q21 _ _ (@Tropic.spot_intro q9 q21 19 _ 33 rfl rfl) q10 _ (Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) 1 2
                                   (@Tropic.Op.scaleMul q9 _ q10 _ 1 2 rfl (Tropic.Op.castRow q9 2)))) _ q80
                                 have q88 := @Cell.height_nonneg qi1 z p w (ieval (rhythm z 8) w)
                                 have q97 := Tropic.Mag.strong _ _ q14 _ _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) q12 q13
                                 have q103 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q21 13 q18 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ q43
                                 have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q21 _ q37 2) _ (@Tropic.Lin.rzTimes q9 q21 _ (@Tropic.Lin.radd q9 q21 _ _ q39 _ _ q33 _ _ (Tropic.spot_intro q9 q21 14 (1 / 2) 33 rfl rfl)
                                   (@Tropic.Op.subRow q9 _ _)) 2)
                                 have q105 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q104)
                                 have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) (@Tropic.Lin.ofGood q9 q21 _ q11 _ _ _ q39 q40) 2
                                 have q110 := fun (q102 : ¬Tropic.Cmp q9 q32 q11 (HPrime.log p)) => have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))
                                   (Tropic.Lin.ofSmall _ _ true _ true _ _ q33 q102) 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ q105 _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q107) :);
                                   (Tropic.Lin.finish q9 q21 true q11 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 33 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 33 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 13)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 33 16))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) 2))) q108 0 (@Tropic.checked q9 q21 _ 33 rfl rfl) (Tropic.Step.pos_one q9) :)
                                 have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ q33 (byContradiction q110) q13 (Tropic.Mag.twoMark q9 q15)
                                 have q115 := Tropic.spot_intro q9 q21 8 (Scale.v q2.h) 33 rfl rfl
                                 have q116 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q21 9 _ 33 rfl rfl) (@Tropic.Mag.rightMark q9 q15 _ _ (@Tropic.Mag.rootMark q9 q15))
                                 have q117 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.r) (Scale.v q2.h) q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                 have q118 := Tropic.Mag.weak _ _ _ q32 _ _ q115 _ _ (@Tropic.spot_intro q9 q21 9 _ 33 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q9 q15)
                                 have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q22) _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
                                 have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ q115 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q13 _ q119
                                   (@Tropic.checked q9 q21 _ 33 rfl rfl)
                                 have q121 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q21 11 _ 33 rfl rfl) q66
                                 have q122 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.h) q14 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                 have q123 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q21 10 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 11 _ 33 rfl rfl) (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q122)
                                   (Tropic.Mag.twoMark q9 q15)
                                 have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q22) _ (Tropic.Mag.plus _ _ _ _ q121 _ q123)
                                 have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 10 q14 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                   (@Settings.on_h q2))) q13 _ q124 (@Tropic.checked q9 q21 _ 33 rfl rfl)
                                 have q143 := Tropic.checked q9 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 33 5)))))))) 33 rfl rfl
                                 have q146 := fun (q1 : ¬Scale.Mod q2.G q7) => have q27 := (fun (q25 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_z q9 q14 q7 q11 q1 (Tropic.Step.prod_left q9 q4 q6 q7 rfl q25) :);
                                   have q28 := (Tropic.Mag.ofMul _ _ _ _ q24 _ _ (Tropic.spot_intro q9 q21 3 q3 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 4 q4 33 rfl rfl) rfl q27 :); have q29 := (Tropic.Mag.plus _ _ _ _
                                   (Tropic.Mag.times _ _ _ _ q23 2) _ (Tropic.Mag.ofUnit _ _ q15 _ q28) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q21 q15 _ (@Tropic.Mag.ofMul q9 q21 q4 _
                                   (Tropic.spot_intro q9 q21 4 q4 33 rfl rfl) q6 _ (@Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) q7 _ (Tropic.spot_intro q9 q21 1 q7 33 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q14 q7 q11 q1))) _ q52 :);
                                   have q65 := (fun (q62 : Tropic.Good q9 false false (multiple z I)) => have q63 := (Tropic.Step.prod_left q9 (multiple z I) q3 q4 rfl q62 :); (Tropic.Step.cmp_z q9 q14 q7 q11 q1
                                   (Tropic.Step.prod_left q9 q4 q6 q7 rfl q63) :) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) mi q65 q66 :); have q70 := (Tropic.Mag.plus _ _ _ _ q67 _
                                   (Tropic.Mag.times _ _ _ _ q69 3) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q61) _ q70 :); have q75 := (fun (q72 : Tropic.Good q9 false false q3) =>
                                   have q73 := (Tropic.Step.prod_right q9 (multiple z I) q3 q4 rfl q72 :); (Tropic.Step.cmp_z q9 q14 q7 q11 q1 (Tropic.Step.prod_left q9 q4 q6 q7 rfl q73) :) :); have q90 := (fun
                                   (q87 : Tropic.Good q9 true true q6) => have q89 := (Tropic.Step.prod_right q9 q4 q6 q7 rfl (Tropic.Step.sign_zero q9 q6 q88 q87) :); (Tropic.Step.cmp_z q9 q14 q7 q11 q1 q89 :) :); have q96 := (fun
                                   (q94 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z q9 q14 q7 q11 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q94) :); have q100 := (fun (q77 : ¬Tropic.Cmp q9 q32 q6 q10) =>
                                   have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) q77 :); have q83 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q82 2 :);
                                   have q92 := (fun (q79 : ¬Tropic.Promo q9 true q6 q20) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q21 20 q20 33 rfl rfl) q79 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q83
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q81) _ q85 :); (Tropic.Lin.finish q9 q21 true q6 true (Tropic.Pack.spot
                                   (Nat.pow 33 5)) (Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 19)) 1) (Tropic.Pack.swap
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) q86 0
                                   (@Tropic.checked q9 q21 _ 33 rfl rfl) q90 :) :); have q93 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q92) :); have q98 := (Tropic.Mag.plus _ _ _ _ q97 _ (@Tropic.Mag.plus q9 q21 q14 _
                                   (@Tropic.Mag.strong q9 q21 q14 q32 q10 _ (Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) q6 _ (Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) q77 (Tropic.Step.cmp_z _ _ _ _ q12)) _
                                   (@Tropic.Mag.weak q9 q21 q14 q32 q6 _ (Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) q20 _ (Tropic.spot_intro q9 q21 20 q20 33 rfl rfl) q93 q96 (@Tropic.Mag.twoMark q9 q14))) :);
                                   have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) q78 (Tropic.Step.cmp_link _ q32 _ _ q93 q96) _ q98
                                   (@Tropic.checked q9 q21 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) _ _
                                   (Tropic.spot_intro q9 q21 7 q10 33 rfl rfl) (byContradiction q100) q96 (Tropic.Mag.twoMark q9 q15) :); have q127 := (fun (q31 : Tropic.Cmp q9 q32 q3 q16) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q9 q21 3 q3 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 12 q16 33 rfl rfl) q31 q75 (Tropic.Mag.twoMark q9 q15) :); have q112 := (Tropic.Mag.plus _ _ _ _ q76 _
                                   (Tropic.Mag.plus _ _ _ _ q101 _ q111) :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q53) _ (Tropic.Mag.plus _ _ _ _ q71 _ q112) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q7 33 rfl rfl) q1 q13 _ q113 (@Tropic.checked q9 q21 _ 33 rfl rfl) :); have q126 := (Tropic.Mag.joinOut _ _ _ _
                                   (Tropic.Mag.joinOut _ _ _ _ q114 q120) q125 :); (Tropic.Mag.finish _ _ q126 :) :); have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 12 q16 33 rfl rfl) q127 :);
                                   have q135 := (fun (q131 : Tropic.Good q9 true true q3) => have q132 := (Tropic.Step.sign_zero q9 q3 (@And.left _ _ (@run_master z p)) q131 :); have q133 := (Tropic.Step.prod_right q9
                                   (multiple z I) q3 q4 rfl q132 :); (Tropic.Step.cmp_z q9 q14 q7 q11 q1 (Tropic.Step.prod_left q9 q4 q6 q7 rfl q133) :) :); have q137 := (fun (q30 : ¬Tropic.Promo q9 true q3 (q3 - q16)) =>
                                   have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (@Tropic.Lin.ofNotPromo q9 q21 q3 _ _ _
                                   (@Tropic.spot_intro q9 q21 6 _ 33 rfl rfl) q30) :); have q130 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q21 _ q3 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 6 _ 33 rfl rfl) q16 _
                                   (@Tropic.spot_intro q9 q21 12 q16 33 rfl rfl) q3 _ (Tropic.spot_intro q9 q21 3 q3 33 rfl rfl) (@Tropic.Op.subRow q9 q3 q16))) _ q129 :); (Tropic.Lin.finish q9 q21 true q3 true (Tropic.Pack.spot
                                   (Nat.pow 33 3)) (Tropic.spot_intro q9 q21 3 q3 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) q130 0
                                   (@Tropic.checked q9 q21 _ 33 rfl rfl) q135 :) :); have q138 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q137) :); have q139 := (Tropic.Mag.strong _ _ q15 _ _ _
                                   (@Tropic.spot_intro q9 q21 6 _ 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@run_master z p))) (Tropic.Step.cmp_link _ q32 _ _ q138 q75) :);
                                   have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q21 q15 _ (@Tropic.Mag.ofMul q9 q21 q4 _ (Tropic.spot_intro q9 q21 4 q4 33 rfl rfl) q6 _ (@Tropic.spot_intro q9 q21 5 q6 33 rfl rfl) q7 _
                                   (@Tropic.spot_intro q9 q21 1 q7 33 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q14 q7 q11 q1))) _ q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q21 q15 _ q67 _ q69) _
                                   (@Tropic.Mag.plus q9 q21 q15 _ (@Tropic.Mag.weak q9 q21 q15 q32 q3 _ (Tropic.spot_intro q9 q21 3 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 6 _ 33 rfl rfl) q138 q75
                                   (Tropic.Mag.twoMark q9 q15)) _ q101) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q140) _ q141 :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q9 q21 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q7 33 rfl rfl) q1 q13 _ q142 q143 :); have q145 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q120) q125 :);
                                   (Tropic.Mag.finish _ _ q145 :)
                                 exact byContradiction q146)
  have l : z.vol z.sea (z.widen X f ⊓ z.earth) ≤
      z.vol z.sea (X ⊓ z.earth) + M * heval (z.cloud p) (z.shade f) := by
    have b (c) : z.density z.sea (z.widen X f ⊓ z.earth) c ≤
        z.density z.sea (X ⊓ z.earth) c + M * z.shade f c :=
      (z.wider_bound X f c).trans (by
        gcongr
        · unfold shade; split <;> norm_num
        · exact k c)
    (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type} {f : Atlas.Chip (capture_3 p) → Prop} (X : Atlas.Land
       (capture_3 p) I) (capture_4 : Type) (w : Atlas.Chip (capture_3 p)), (∀ (c : Atlas.Chip (capture_3 p)), Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf (fun c => if f c then ⊤ else X c) (Atlas.earth
       (capture_3 p) I)) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) ≤ Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf X (Atlas.earth
       (capture_3 p) I)) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) + Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.earth
       (capture_3 p) I) w / (Atlas.Chip.cell w).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) * if f c then 1 else 0) → ((Atlas.measure (capture_3 p)).eval fun x =>
       Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf (fun c => if f c then ⊤ else X c) (Atlas.earth (capture_3 p) I)) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
       (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1)) ≤ ((Atlas.measure (capture_3 p)).eval fun x => Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.landInf X (Atlas.earth
       (capture_3 p) I)) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1)) + Atlas.len (Atlas.sea (capture_3 p) I) (Atlas.earth
       (capture_3 p) I) w / (Atlas.Chip.cell w).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) * (Atlas.measure (capture_3 p)).eval fun x => if f x then 1 else 0 from
       (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q4 := fixed StationField
        let q5 := z.k
        let q12 := fixed ℝ
        let q20 := atlases z
        let q21 := maps z
        let q24 := GermKit.U.standard Type
        let q31 := chip z p
        let q33 := fixed Prop
        let q49 := parcel z p I
        let q52 := z.L
        let q76 : (Land z p I) := sea z
        let q77 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49
          (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) q76
        let q78 : (Land z p I) := earth z
        let q79 := widen z X f ⊓ q78
        let q80 := Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ =>
          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 q77 q79
        let q84 := area z
        have q97 := @instMinLand._proof_1 qi1 z p I (widen z X f) q78
        have q165 := fun (q98 : ShelfModel.Stage) => have q163 := (fun (q99 : ShelfModel.Sample → StationField) (q100 : Rep q98 q5 q99) => have q107 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q99
          (@Transfer.Prog.models_empty q98) q100 :); have q161 := (fun (q101 : ShelfModel.Sample → Nat.Primes) (q102 : Rep q98 p q101) => have q159 := (fun (q103 : ShelfModel.Sample → ℕ) (q104 : Rep q98 z.n q103) =>
          have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q103 q107 q104 :); have q157 := (fun (q105 : ShelfModel.Sample → ℝ) (q106 : Rep q98 z.bar q105) => have q109 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ z.bar _ q105 q108 q106 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q109 :); have q156 := (fun (q111 : Reidx q98)
          (q112 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q99 (q111.run i)) p (q103 (q111.run i)) (q105 (q111.run i))) (q113 : Rep q111.stage q21 q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q4 _ z.k _ (fun i => q99 (q111.run i)) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx q100 q111) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q101
          (q111.run i)) q114 (Rep.reidx q102 q111) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q103 (q111.run i)) q115 (Rep.reidx q104 q111) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ z.bar _ (fun i => q105 (q111.run i)) q116 (Rep.reidx q106 q111) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q112 q117 q113 :);
          have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q31 _ (fun i => Atlas.Chip (q112 i (q101 (q111.run i))))
          (@Transfer.Prog.models_empty q111.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q33 _ (fun i => Prop) q120 (@Transfer.tr_std q111.stage Type Prop) :); have q122 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q155 := (fun (q123 : Reidx q111.stage) (q124 : (i : ShelfModel.Sample) → Atlas.Chip (q112 (q123.run i) (q101 (q111.run (q123.run i)))) → Prop) (q125 : Rep q123.stage f q124) =>
          have q128 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q99 (q111.run (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx (Rep.reidx q100 q111) q123) :);
          have q129 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q101 (q111.run (q123.run i))) q128 (Rep.reidx (Rep.reidx q102 q111) q123) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ z.n _ (fun i => q103 (q111.run (q123.run i))) q129 (Rep.reidx (Rep.reidx q104 q111) q123) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q105 (q111.run (q123.run i))) q130 (Rep.reidx
          (Rep.reidx q106 q111) q123) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q112 (q123.run i)) q131 (@Rep.reidx _ q20 _ q21 q112 q113 q123) :);
          have q153 := (fun (q126 : ShelfModel.Sample → Type) (q127 : Rep q123.stage I q126) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ q126 q132 q127 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q133 :); have q152 := (fun (q135 : Reidx q123.stage) (q136 : (i : ShelfModel.Sample) → Atlas.Land (q112 (q123.run (q135.run i)) (q101 (q111.run (q123.run (q135.run i))))) (q126
          (q135.run i))) (q137 : Rep q135.stage X q136) => have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q104 q111) q123) q135 :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q100 q111) q123) q135 :);
          have q140 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q99 (q111.run (q123.run (q135.run i)))) (@Transfer.Prog.models_empty q135.stage) q139 :); have q141 := (Rep.reidx (Rep.reidx
          (Rep.reidx q102 q111) q123) q135 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q101 (q111.run (q123.run (q135.run i)))) q140 q141 :); have q143 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q103 (q111.run (q123.run (q135.run i)))) q142 q138 :); have q144 := (Rep.reidx (Rep.reidx (Rep.reidx q106 q111) q123) q135 :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ z.bar _ (fun i => q105 (q111.run (q123.run (q135.run i)))) q143 q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q112 (q123.run
          (q135.run i))) q145 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q112 q113 q123) q135) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q126 (q135.run i)) q146 (Rep.reidx q127 q135) :);
          have q148 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q124 (q135.run i)) q147 (@Rep.reidx _ _ _ f q124 q125 q135) :); have q149 := (Transfer.Prog.models_push _
          (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ X _ q136 q148 q137 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q147 :); have q151 := (@Transfer.Prog.fits q135.stage
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => (c : Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) → Rack (Atlas.Chip.P c) ρ.1.1.2) (fun ρ c => if ρ.1.2 c then ⊤ else ρ.2 c) (Transfer.Prog.push
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
          (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) f) X) q49 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q99 (q111.run (q123.run (q135.run i)))⟩, q101 (q111.run (q123.run (q135.run i)))⟩, q103 (q111.run (q123.run
          (q135.run i)))⟩, q105 (q111.run (q123.run (q135.run i)))⟩, q112 (q123.run (q135.run i))⟩, q126 (q135.run i)⟩, q124 (q135.run i)⟩, q136 i⟩) q149 q150 :); (Transfer.doneBase q135.stage _ q151 :) :);
          (Transfer.discharge _ _ q49 _ _ q134 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123.stage (Type 1) Type) q153 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q122 q155 :) :);
          (Transfer.discharge _ _ q20 _ _ q110 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 Type ℝ) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 Type ℕ) q159 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 Type Nat.Primes) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) StationField) q163 :)
        let q180 : (Hy ℝ) := hnatCast z.n
        let q181 := NF.dg q5
        let q182 := hcard q52
        let q183 : (Hy ℝ) := hnatCast q182
        let q184 := q181 * q183
        let q202 := X ⊓ q78
        let q205 := Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ =>
          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 q77 q202
        have q223 := @density._proof_1 qi1 z p I q76 q78 w
        let q224 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 (Transfer.Prog.push
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 q77 q78) w) q12 q223
        let q225 := q224 / Cell.freq w
        have q226 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q225 q84
        have q227 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q224 (Cell.freq w)
        let q258 := cloud z p
        let q259 := HFinset.pred (supp q258)
        let q260 := density z q76 q79
        let q261 := opackOn q259 q260
        have q320 := @density._proof_1 qi1 z p I q76 q79
        have q321 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv
        let q324 := Arr q31 q12
        let q328 := vol z q76 q202
        let q329 := heval q258 (shade z f)
        let q330 := M * q329
        let q331 := opackOn q259 (density z q76 q202)
        have q374 := @density._proof_1 qi1 z p I q76 q202
        let q406 := opackOn q259 (shade z f)
        have q461 := fun (q1 : ShelfModel.Stage) => have q459 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q457 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q455 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q453 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q452 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
          (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage q21 q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q25 (Rep.reidx q7 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
          (q17.run i)) q26 (Rep.reidx q9 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q27 (Rep.reidx q11 q17) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q18 q28 q19 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q24 _ q31 _ (fun i => Atlas.Chip (q18 i (q6 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q33 _ (fun i => Prop) q32
          (@Transfer.tr_std q17.stage Type Prop) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q450 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q17.stage I q22) => have q449 := (fun
          (q36 : Reidx q17.stage) (q37 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q36.run i) (q6 (q17.run (q36.run i)))) → Prop) (q38 : Rep q36.stage f q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
          (fun i => q2 (q17.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q3 q17) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
          (q36.run i))) q39 (Rep.reidx (Rep.reidx q7 q17) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run i))) q40 (Rep.reidx (Rep.reidx q9 q17) q36) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run i))) q41 (Rep.reidx (Rep.reidx q11 q17) q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q36.run i)) q42 (@Rep.reidx _ q20 _ q21 q18 q19 q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q36.run i)) q43
          (Rep.reidx q23 q36) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q44 :); have q448 := (fun (q46 : Reidx q36.stage) (q47 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q36.run
          (q46.run i)) (q6 (q17.run (q36.run (q46.run i))))) (q22 (q36.run (q46.run i)))) (q48 : Rep q46.stage X q47) => have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run
          (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q36) q46) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q36.run
          (q46.run i)))) q53 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q36) q46) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run (q46.run i)))) q54 (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q17) q36) q46) :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q36) q46 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run (q46.run i)))) q55 q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q36.run (q46.run i))) q57 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q36) q46) :);
          have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q58 :); have q446 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q46.stage q52 q50) => have q445 := (fun (q60 : Reidx q46.stage)
          (q61 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i))))))) (q62 : Rep q60.stage w q61) => have q63 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q17) q36) q46) q60 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q36) q46) q60 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q36) q46) q60 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run (q46.run (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q36.run (q46.run (q60.run i))))) q66 q64 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run (q46.run
          (q60.run i))))) q67 q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run (q46.run (q60.run i))))) q68 (Rep.reidx q56 q60) :); have q70 := (Transfer.Prog.models_push _
          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q36.run (q46.run (q60.run i)))) q69 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q36) q46) q60) :);
          have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q70 :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q36) q46) q60 :);
          have q254 : (∀ (q72 : Cell z p) (q73 : Reidx q60.stage) (q74 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (p := q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (q18
            (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))), Rep q73.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))
            (p := q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))) q72 q74 → Transfer.Tr q73.stage (Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
            (ρ : (_ : Unit) × ℝ) => ℝ) q12 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q12 Transfer.Prog.empty (density z q76 q79 q72)) (density z q76 q202 q72 + M * shade z f q72))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ)
            (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q22 (q36.run (q46.run (q60.run
            (q73.run i))))) (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (fun (c : Atlas.Chip (k₀ := q2
            (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (p := q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))) =>
            if q37 (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run
            (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K)) (Nat.cast (Nat.card (q50 (q60.run
            (q73.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))))) (Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6
            (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (q47 (q60.run (q73.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run
            (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run
            (q73.run i)))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) + Atlas.len
            (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (I := q22 (q36.run (q46.run (q60.run (q73.run i))))) (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
            (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run
            (q73.run i)))))) (q61 (q73.run i)) / (Atlas.Chip.cell (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i))).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run
            (q73.run i)))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) * if q37 (q46.run
            (q60.run (q73.run i))) (q74 i) then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ)
            () (Atlas.len (I := q22 (q36.run (q46.run (q60.run (q73.run i))))) (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run
            (q73.run i)))))) (Atlas.landInf (fun (c : Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (p := q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6
            (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))) => if q37 (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run
            (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run
            (q73.run i)))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))))) (Atlas.len
            (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (q47 (q60.run (q73.run i))) (Atlas.earth (q18
            (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b / (HMul.hMul (α := ℝ) (Nat.cast
            (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run
            (q36.run (q46.run (q60.run (q73.run i))))))) + Atlas.len (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (I := q22 (q36.run (q46.run (q60.run (q73.run i))))) (Atlas.sea (q18 (q36.run (q46.run (q60.run
            (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
            (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i)) / (Atlas.Chip.cell (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i))).b / (HMul.hMul (α := ℝ) (Nat.cast
            (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run
            (q36.run (q46.run (q60.run (q73.run i))))))) * if q37 (q46.run (q60.run (q73.run i))) (q74 i) then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) : ℝ)) := (fun (q72 : Cell z p) (q73 : Reidx q60.stage)
          (q74 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))) (q75 : Rep q73.stage q72 q74) =>
          have q81 := (@density._proof_1 qi1 z p I q76 q79 q72 :); let q82 := (Transfer.Prog.read
          ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q80 q72) q12 q81 :); let q83 := (q82 / Cell.freq q72 :); have q85 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q83 q84 :);
          have q86 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q82 (Cell.freq q72) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))
          (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ q4 _ _ _ q65 q73) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) q87
          (Rep.reidx q64 q73) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) q88 (Rep.reidx q63 q73) :); have q90 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) q89 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q56 q60) q73) :); have q91 := (Rep.reidx (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _
          (@Rep.reidx _ q20 _ q21 q18 q19 q36) q46) q60) q73 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q36.run (q46.run (q60.run
          (q73.run i))))) q90 q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q36.run (q46.run (q60.run (q73.run i))))) q92 (Rep.reidx q93 q73) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
          (@sea._proof_1 qi1 z p I) _ q94 :); have q96 := (@Transfer.Prog.models_push q73.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
          (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
          (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) q76 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q6
          (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q18 (q36.run (q46.run (q60.run (q73.run i))))⟩, q22 (q36.run
          (q46.run (q60.run (q73.run i))))⟩) (fun i => Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) q94 q95 :);
          have q166 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q37 (q46.run (q60.run (q73.run i)))) q94 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
          (@Rep.reidx _ _ _ f q37 q38 q46) q60) q73) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ X _ (fun i => q47 (q60.run (q73.run i))) q166 (@Rep.reidx _ q49 _ X _
          (@Rep.reidx _ q49 _ X q47 q48 q60) q73) :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q165) _ q167 :); have q169 := (@Transfer.Prog.models_push q73.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) (widen z X f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q8
          (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q18 (q36.run (q46.run (q60.run (q73.run i))))⟩, q22 (q36.run (q46.run (q60.run (q73.run i))))⟩) (fun i c => if q37
          (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) q94 q168 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q94 :); have q171 := (@Transfer.Prog.models_push q73.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) (widen z X f)) q78 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q8
          (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q18 (q36.run (q46.run (q60.run (q73.run i))))⟩, q22 (q36.run (q46.run (q60.run (q73.run i))))⟩, fun c => if q37
          (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c⟩) (fun i => Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run
          (q60.run (q73.run i)))))) q169 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ q79 _ (fun i => Atlas.landInf (fun c => if q37 (q46.run (q60.run
          (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) q96
          (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q171) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 _ q72 _ q74 q172 q75 :); have q174 := (@Transfer.Prog.models_empty q73.stage :);
          have q175 := (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q173 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q82 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run
          (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) (Atlas.earth (q18 (q36.run (q46.run
          (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i)) q174 q175 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Cell.freq._proof_1 qi1 z p q72) _ (@Transfer.Prog.models_push _ _ _ q31 _ q72 _ q74 q92 q75) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q72) _ (fun i => (Atlas.Chip.cell (q74 i)).b) q176 q177 :);
          have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q83 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run
          (q60.run (q73.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run
          (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b) (@Transfer.Prog.models_empty q73.stage) (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q178) :);
          have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q174 (@Rep.reidx _ q4 _ _ _ q65 q73)) :); have q186 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ q181 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K)) q174 q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q52 _ (fun i => q50 (q60.run
          (q73.run i))) q174 (Rep.reidx (Rep.reidx q51 q60) q73) :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q52) _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q182 _ (fun i => Nat.card
          (q50 (q60.run (q73.run i)))) q174 q188 :); have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q182) _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q183 _ (fun i =>
          Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) q186 q190 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q181 q183) _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ q184 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i))))) q174 q192 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q174 (Rep.reidx q63 q73)) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run
          (q36.run (q46.run (q60.run (q73.run i))))))) q193 q194 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q184 q180) _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
          (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run
          (q73.run i))))))) q174 q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) q197 q194 :);
          have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q180) _ q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q84 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run
          (q73.run i))))))) q179 q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (density z q76 q79 q72) _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run
          (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q73.run i))) c then ⊤ else q47 (q60.run (q73.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run
          (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run
          (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))))
          (@Transfer.Prog.models_empty q73.stage) (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q200) :); let q203 := (density z q76 q202 q72 :); let q204 := (M * shade z f q72 :); have q206 := (@density._proof_1 qi1 z p I q76 q202 q72 :);
          let q207 := (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q205 q72) q12 q206 :); let q208 := (q207 / Cell.freq q72 :); have q209 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q208 q84 :);
          have q210 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q207 (Cell.freq q72) :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 _ X _ (fun i => q47 (q60.run (q73.run i))) q94
          (@Rep.reidx _ q49 _ X _ (@Rep.reidx _ q49 _ X q47 q48 q60) q73) :); have q212 := (@Transfer.Prog.models_push q73.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) X) q78 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q8 (q17.run
          (q36.run (q46.run (q60.run (q73.run i)))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))⟩, q18 (q36.run (q46.run (q60.run (q73.run i))))⟩, q22 (q36.run (q46.run (q60.run (q73.run i))))⟩, q47 (q60.run (q73.run i))⟩)
          (fun i => Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) q211 q170 :);
          have q213 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinLand._proof_1 qi1 z p I X q78) _ q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ q202 _ (fun i => Atlas.landInf
          (q47 (q60.run (q73.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) q96 q213 :);
          have q215 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 _ q72 _ q74 q214 q75 :); have q216 := (Transfer.Prog.rep_read _ _ _ _ _ q206 _ q215 :); have q217 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ q207 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (q47
          (q60.run (q73.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i)) q174 q216 :);
          have q218 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q72) _ (fun i => (Atlas.Chip.cell (q74 i)).b) q217 q177 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q208 _ (fun i => Atlas.len (Atlas.sea
          (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (q47 (q60.run (q73.run i))) (Atlas.earth (q18 (q36.run
          (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b) q174
          (Transfer.Prog.rep_read _ _ _ _ _ q210 _ q218) :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q84 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast
          (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) q219 q199 :);
          have q221 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q203 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run
          (q60.run (q73.run i)))))) (Atlas.landInf (q47 (q60.run (q73.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q73.run i))))))) (q74 i) / (Atlas.Chip.cell (q74 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run
          (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))) q174 (Transfer.Prog.rep_read _ _ _ _ _ q209 _ q220) :); have q222 := (@instMulHy._proof_1 ℝ Real.instMul M
          (shade z f q72) :); have q228 := (Transfer.Prog.rep_read _ _ _ _ _ q223 _ (@Transfer.Prog.models_push _ _ _ q31 _ w _ _ (@Transfer.Prog.models_push _ _ _ q49 q77 q78 _ _ q96 q170) (@Rep.reidx _ q31 _ w q61 q62 q73)) :);
          have q229 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q224 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run
          (q60.run (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i))) q174 q228 :);
          have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p w) _ (@Transfer.Prog.models_push _ _ _ q31 _ w _ _ q92 (@Rep.reidx _ q31 _ w q61 q62 q73)) :); have q231 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ (Cell.freq w) _ (fun i => (Atlas.Chip.cell (q61 (q73.run i))).b) q229 q230 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q225 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run
          (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i)) / (Atlas.Chip.cell (q61 (q73.run i))).b) q174 (Transfer.Prog.rep_read _ _ _ _ _ q227 _ q231) :); have q233 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ q84 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run
          (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) q232 q199 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ M _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run
          (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i)) / (Atlas.Chip.cell (q61 (q73.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast
          (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))))) q174
          (Transfer.Prog.rep_read _ _ _ _ _ q226 _ q233) :); have q235 := (@ite_internal q12 (q72 ∈ f) (propDecidable (q72 ∈ f)) 1 0 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q12 _ (fun i => ℝ) q174
          (@Transfer.tr_std q73.stage Type ℝ) :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q31 _ (fun i => Atlas.Chip (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q73.run i)))))))) q174 (@Transfer.Prog.rep_readType _ _ _ _ _ q92) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q33 _ (fun i => Prop) q237 (@Transfer.tr_std q73.stage Type Prop) :); have q239 := (Rep.reidx
          (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q37 q38 q46) q60) q73 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q31 q33) _ f _ (fun i => q37 (q46.run (q60.run (q73.run i)))) q238 q239 :);
          have q241 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ q72 _ q74 q240 q75 :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q31 q33 f q72) _ q241 :); have q243 := (Transfer.Prog.models_push _
          (fun ρ => Prop) q33 _ (ieval f q72) _ (fun i => q37 (q46.run (q60.run (q73.run i))) (q74 i)) q174 q242 :); have q244 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ =>
          Prop) q33 _ (truthData (q72 ∈ f)) _ (fun i => q37 (q46.run (q60.run (q73.run i))) (q74 i)) q236 (Transfer.rep_truthData (q72 ∈ f) _ q244) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q12 _ 1 _ (fun i => 1) q245
          (@Transfer.tr_std q73.stage ℝ 1) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q12 _ 0 _ (fun i => 0) q246 (@Transfer.tr_std q73.stage ℝ 0) :); have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q12
          (truthData (q72 ∈ f)) 1 0) _ q247 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (shade z f q72) _ (fun i => if q37 (q46.run (q60.run (q73.run i))) (q74 i) then 1 else 0) q234
          (Transfer.rep_rewrite _ _ _ q235 _ _ q248) :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q204 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run
          (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q73.run i)))))) (q61 (q73.run i)) / (Atlas.Chip.cell (q61 (q73.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8
          (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) * if q37 (q46.run (q60.run (q73.run i))) (q74 i) then 1 else 0) q221
          (Transfer.Prog.rep_read _ _ _ _ _ q222 _ q249) :); have q251 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q203 q204) _ q250 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
          (q203 + q204) _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (Atlas.landInf (q47 (q60.run
          (q73.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i))))))) (q74 i) / (Atlas.Chip.cell
          (q74 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))) * Nat.cast
          (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) + Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q73.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q73.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) (q22 (q36.run (q46.run (q60.run (q73.run i)))))) (q61 (q73.run i)) / (Atlas.Chip.cell (q61
          (q73.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q73.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q73.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run
          (q73.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q73.run i))))))) * if q37 (q46.run (q60.run (q73.run i))) (q74 i) then 1 else 0) q201 q251 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q252 :) :); have q255 := (@Transfer.tr_all q60.stage q31 (fun i => Atlas.Chip (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i))))))) (fun c =>
          density z q76 q79 c ≤ density z q76 q202 c + M * shade z f c) (fun i c => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i)))))) (q22 (q36.run (q46.run (q60.run i)))))
          (Atlas.landInf (fun c => if q37 (q46.run (q60.run i)) c then ⊤ else q47 (q60.run i) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i)))))) (q22 (q36.run (q46.run
          (q60.run i)))))) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run i))))).K) * Nat.cast (Nat.card (q50 (q60.run i))) * Nat.cast (q8 (q17.run (q36.run (q46.run
          (q60.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run i)))))) ≤ Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i)))))) (q22 (q36.run (q46.run (q60.run i)))))
          (Atlas.landInf (q47 (q60.run i)) (Atlas.earth (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i)))))) (q22 (q36.run (q46.run (q60.run i)))))) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ (q2
          (q17.run (q36.run (q46.run (q60.run i))))).K) * Nat.cast (Nat.card (q50 (q60.run i))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run i)))))) + Atlas.len (Atlas.sea (q18
          (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i)))))) (q22 (q36.run (q46.run (q60.run i))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run i))) (q6 (q17.run (q36.run (q46.run (q60.run i)))))) (q22 (q36.run
          (q46.run (q60.run i))))) (q61 i) / (Atlas.Chip.cell (q61 i)).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run i))))).K) * Nat.cast (Nat.card (q50 (q60.run i))) * Nat.cast (q8 (q17.run (q36.run (q46.run
          (q60.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run i)))))) * if q37 (q46.run (q60.run i)) c then 1 else 0) q71 q254 :); have q444 := (fun (q256 : Reidx q60.stage) (q257 : ∀ (i : ShelfModel.Sample) (c : Atlas.Chip
          (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))), Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q256.run i))) c then ⊤ else q47 (q60.run (q256.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run
          (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i))))))) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run
          (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) ≤ Atlas.len
          (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (q47 (q60.run (q256.run i))) (Atlas.earth (q18
          (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i))))))) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run
          (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run
          (q256.run i))))))) + Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.earth (q18 (q36.run
          (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (q61 (q256.run i)) / (Atlas.Chip.cell (q61 (q256.run i))).b / (Nat.cast
          (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run
          (q36.run (q46.run (q60.run (q256.run i))))))) * if q37 (q46.run (q60.run (q256.run i))) c then 1 else 0) => have q262 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run (q46.run
          (q60.run (q256.run i)))))) (@Transfer.Prog.models_empty q256.stage) (@Rep.reidx _ q4 _ _ _ q65 q256) :); have q263 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q36.run (q46.run
          (q60.run (q256.run i)))))) q262 (Rep.reidx q64 q256) :); have q264 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) q263 (Rep.reidx q63 q256) :);
          have q265 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) q264 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q56 q60) q256) :); have q266 := (Rep.reidx
          (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q36) q46) q60) q256 :); have q267 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i =>
          q18 (q36.run (q46.run (q60.run (q256.run i))))) q265 q266 :); have q268 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q31 _
          (fun i => Atlas.Chip (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) (@Transfer.Prog.models_empty q256.stage) q268 :); have q270 := (Transfer.Prog.rep_read _ _ _ _ _
          (@cloud._proof_1 qi1 z p) _ q267 :); have q271 := (@Transfer.Prog.models_push q256.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q31) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q24 Transfer.Prog.empty q31) q258 (fun i => ⟨PUnit.unit, Atlas.Chip (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))⟩) (fun i => Atlas.measure (q18 (q36.run (q46.run
          (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) q269 q270 :);
          have q322 : (∀ (q272 : Obj.El q31) (q273 : Reidx q256.stage) (q274 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (p := q6 (q17.run (q36.run (q46.run (q60.run
            (q256.run (q273.run i))))))) (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))))), Rep q273.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip
            (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (p := q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run
            (q36.run (q46.run (q60.run (q256.run (q273.run i))))))))) q272 q274 → Rep q273.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun
            (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HDiv.hDiv (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q12 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
            ℝ) q12 Transfer.Prog.empty (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
            (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
            (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => ℝ) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => Atlas.len (k₀ := ρ.1.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.2)
            (A := ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) (I := ρ.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun
            (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) => Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2)
            (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q80 q272) q12 (q320 q272) / Cell.freq q272)) q84) q12 (q321 (Transfer.Prog.read
            ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2)
            (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => ℝ) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => Atlas.len (k₀ := ρ.1.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.2)
            (A := ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) (I := ρ.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun
            (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) => Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2)
            (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q80 q272) q12 (q320 q272) / Cell.freq q272) q84)) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
            (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q22 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))) (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run
            (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (Atlas.landInf (fun (c : Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (p := q6 (q17.run (q36.run
            (q46.run (q60.run (q256.run (q273.run i))))))) (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))))) => if q37 (q46.run (q60.run (q256.run
            (q273.run i)))) c then ⊤ else q47 (q60.run (q256.run (q273.run i))) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run
            (q46.run (q60.run (q256.run (q273.run i)))))))) (q274 i) / (Atlas.Chip.cell (q274 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))).K)) (Nat.cast
            (Nat.card (q50 (q60.run (q256.run (q273.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))))).1.2 (Sigma.mk
            (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q22 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))) (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6
            (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (Atlas.landInf (fun (c : Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q256.run
            (q273.run i))))))) (p := q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))))) =>
            if q37 (q46.run (q60.run (q256.run (q273.run i)))) c then ⊤ else q47 (q60.run (q256.run (q273.run i))) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run
            (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q274 i) / (Atlas.Chip.cell (q274 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run
            (q273.run i))))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q256.run (q273.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run
            (q273.run i))))))))).2) := (fun (q272 : Obj.El q31) (q273 : Reidx q256.stage) (q274 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q256.run (q273.run i))))))))) (q275 : Rep q273.stage q272 q274) => have q276 := (@density._proof_1 qi1 z p I q76 q79 q272 :); let q277 := (Transfer.Prog.read
          ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q80 q272) q12 q276 :); let q278 := (q277 / Cell.freq q272 :); have q279 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q278 q84 :);
          have q280 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q277 (Cell.freq q272) :); have q281 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q273.run i))))))) (@Transfer.Prog.models_empty q273.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q65 q256) q273) :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) q281 (Rep.reidx (Rep.reidx q64 q256) q273) :); have q283 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run (q46.run (q60.run
          (q256.run (q273.run i))))))) q282 (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q273) :); have q284 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q273.run i))))))) q283 (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx q56 q60) q256) q273) :); have q285 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i =>
          q18 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))) q284 (@Rep.reidx _ q20 _ q21 _ q266 q273) :); have q286 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q36.run (q46.run (q60.run (q256.run
          (q273.run i)))))) q285 (@Rep.reidx _ q24 _ I _ (@Rep.reidx _ q24 _ I _ q93 q256) q273) :); have q287 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q286 :); have q288 := (@Transfer.Prog.models_push q273.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) q76 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q273.run i))))))⟩, q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q18 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))⟩, q22
          (q36.run (q46.run (q60.run (q256.run (q273.run i)))))⟩) (fun i => Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run
          (q60.run (q256.run (q273.run i))))))) q286 q287 :); have q289 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q37 q38 q46) q60) q256) q273 :); have q290 := (Transfer.Prog.models_push _ (fun ρ =>
          Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q37 (q46.run (q60.run (q256.run (q273.run i))))) q286 q289 :); have q291 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ X _ (fun i => q47 (q60.run (q256.run (q273.run i)))) q290 (@Rep.reidx _ q49 _ X _ (@Rep.reidx _ q49 _ X _ (@Rep.reidx _ q49 _ X q47 q48 q60) q256) q273) :);
          have q292 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q165) _ q291 :); have q293 := (@Transfer.Prog.models_push q273.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) (widen z X f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q273.run i))))))⟩, q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q18 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))⟩, q22
          (q36.run (q46.run (q60.run (q256.run (q273.run i)))))⟩) (fun i c => if q37 (q46.run (q60.run (q256.run (q273.run i)))) c then ⊤ else q47 (q60.run (q256.run (q273.run i))) c) q286 q292 :);
          have q294 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q286 :); have q295 := (@Transfer.Prog.models_push q273.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) (widen z X f)) q78 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q273.run i))))))⟩, q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))⟩, q18 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))⟩, q22
          (q36.run (q46.run (q60.run (q256.run (q273.run i)))))⟩, fun c => if q37 (q46.run (q60.run (q256.run (q273.run i)))) c then ⊤ else q47 (q60.run (q256.run (q273.run i))) c⟩) (fun i => Atlas.earth (q18 (q36.run (q46.run (q60.run
          (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) q293 q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ =>
          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ q79 _ (fun i => Atlas.landInf (fun c => if q37 (q46.run (q60.run (q256.run (q273.run i)))) c then ⊤ else q47 (q60.run (q256.run (q273.run i))) c) (Atlas.earth (q18 (q36.run (q46.run
          (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) q288 (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q295) :);
          have q297 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 _ q272 _ q274 q296 q275 :); have q298 := (@Transfer.Prog.models_empty q273.stage :);
          have q299 := (Transfer.Prog.rep_read _ _ _ _ _ q276 _ q297 :); have q300 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q277 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6
          (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q256.run (q273.run i)))) c then ⊤ else q47 (q60.run
          (q256.run (q273.run i))) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run
          (q273.run i)))))))) (q274 i)) q298 q299 :); have q301 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q272) _ (@Transfer.Prog.models_push _ _ _ q31 _ q272 _ q274 q285 q275) :);
          have q302 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q272) _ (fun i => (Atlas.Chip.cell (q274 i)).b) q300 q301 :); have q303 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q278 _ (fun i => Atlas.len
          (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) (Atlas.landInf (fun c =>
          if q37 (q46.run (q60.run (q256.run (q273.run i)))) c then ⊤ else q47 (q60.run (q256.run (q273.run i))) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q273.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q273.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) (q274 i) / (Atlas.Chip.cell (q274 i)).b) (@Transfer.Prog.models_empty q273.stage) (Transfer.Prog.rep_read _ _ _ _ _ q280 _ q302) :);
          have q304 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q298 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q65 q256) q273)) :);
          have q305 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q181 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))).K)) q298 q304 :); have q306 := (Rep.reidx (Rep.reidx
          (Rep.reidx q51 q60) q256) q273 :); have q307 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q52 _ (fun i => q50 (q60.run (q256.run (q273.run i)))) q298 q306 :); have q308 := (Transfer.Prog.rep_read _ _ _ _ _
          (hcard._proof_1 q52) _ q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q182 _ (fun i => Nat.card (q50 (q60.run (q256.run (q273.run i))))) q298 q308 :); have q310 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q182) _ q309 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q183 _ (fun i => Nat.cast (Nat.card (q50 (q60.run (q256.run (q273.run i)))))) q305 q310 :);
          have q312 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q181 q183) _ q311 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q184 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q273.run i))))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run (q273.run i)))))) q298 q312 :); have q314 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8
          (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) q313 (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q298
          (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q273))) :); have q315 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q184 q180) _ q314 :); have q316 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _
          (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run (q273.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run
          (q256.run (q273.run i)))))))) q298 q315 :); have q317 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) q316
          (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q298 (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q273))) :);
          have q318 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q180) _ q317 :); have q319 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q84 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q273.run i))))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run (q273.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q273.run i))))))) * Nat.cast (q8 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q273.run i)))))))) q303 q318 :); (Transfer.Prog.rep_read _ _ _ _ _ q279 _ q319 :) :); have q323 := (opackOn_rep q31 _ q260 _ _ (fun i x => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run
          (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q256.run i))) c then ⊤ else q47 (q60.run
          (q256.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast
          (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run
          (q36.run (q46.run (q60.run (q256.run i)))))))) q268 (@Transfer.tr_std q256.stage Type ℝ) q322 q259 :); have q325 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q324 _ q261 _ (fun i x => Atlas.len (Atlas.sea (q18 (q36.run
          (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run (q256.run i))) c then ⊤ else q47
          (q60.run (q256.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run
          (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) q271 q323 :); have q326 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q31 q258 q261) _ q325 :);
          have q327 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (vol z q76 q79) _ (fun i => (Atlas.measure (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))).eval fun x =>
          Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (fun c => if q37 (q46.run (q60.run
          (q256.run i))) c then ⊤ else q47 (q60.run (q256.run i)) c) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run
          (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) (@Transfer.Prog.models_empty q256.stage) q326 :);
          have q375 : (∀ (q332 : Obj.El q31) (q333 : Reidx q256.stage) (q334 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) (p := q6 (q17.run (q36.run (q46.run (q60.run
            (q256.run (q333.run i))))))) (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))), Rep q333.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip
            (k₀ := q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) (p := q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run
            (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))) q332 q334 → Rep q333.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun
            (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HDiv.hDiv (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q12 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
            ℝ) q12 Transfer.Prog.empty (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
            (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
            (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => ℝ) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => Atlas.len (k₀ := ρ.1.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.2)
            (A := ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) (I := ρ.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun
            (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) => Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2)
            (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q205 q332) q12 (q374 q332) / Cell.freq q332)) q84) q12 (q321 (Transfer.Prog.read
            ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2)
            (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => ℝ) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2)
            (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2)
            (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => Atlas.len (k₀ := ρ.1.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.2)
            (A := ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) (I := ρ.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun
            (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2)
            (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2) (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) => Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2)
            (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q205 q332) q12 (q374 q332) / Cell.freq q332) q84)) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
            (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run
            (q256.run (q333.run i))))))) (Atlas.landInf (q47 (q60.run (q256.run (q333.run i)))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))
            (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q334 i) / (Atlas.Chip.cell (q334 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))).K))
            (Nat.cast (Nat.card (q50 (q60.run (q256.run (q333.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))).1.2
            (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run
            (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) (Atlas.landInf (q47 (q60.run (q256.run (q333.run i)))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run
            (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q334 i) / (Atlas.Chip.cell (q334 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q17.run
            (q36.run (q46.run (q60.run (q256.run (q333.run i))))))).K)) (Nat.cast (Nat.card (q50 (q60.run (q256.run (q333.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) * Nat.cast (q8 (q17.run
            (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))).2) := (fun (q332 : Obj.El q31) (q333 : Reidx q256.stage) (q334 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6
          (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))) (q335 : Rep q333.stage q332 q334) => have q336 := (@density._proof_1 qi1 z p I q76 q202 q332 :); let q337 := (Transfer.Prog.read
          ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 q205 q332) q12 q336 :); let q338 := (q337 / Cell.freq q332 :); have q339 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q338 q84 :);
          have q340 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q337 (Cell.freq q332) :); have q341 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q333.run i))))))) (@Transfer.Prog.models_empty q333.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q65 q256) q333) :); have q342 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) q341 (Rep.reidx (Rep.reidx q64 q256) q333) :); have q343 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q36.run (q46.run (q60.run
          (q256.run (q333.run i))))))) q342 (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q333) :); have q344 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q333.run i))))))) q343 (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx q56 q60) q256) q333) :); have q345 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i =>
          q18 (q36.run (q46.run (q60.run (q256.run (q333.run i)))))) q344 (@Rep.reidx _ q20 _ q21 _ q266 q333) :); have q346 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22 (q36.run (q46.run (q60.run (q256.run
          (q333.run i)))))) q345 (@Rep.reidx _ q24 _ I _ (@Rep.reidx _ q24 _ I _ q93 q256) q333) :); have q347 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q346 :); have q348 := (@Transfer.Prog.models_push q333.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) q76 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q333.run i))))))⟩, q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))⟩, q18 (q36.run (q46.run (q60.run (q256.run (q333.run i)))))⟩, q22
          (q36.run (q46.run (q60.run (q256.run (q333.run i)))))⟩) (fun i => Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run
          (q60.run (q256.run (q333.run i))))))) q346 q347 :); have q349 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 _ X _ (fun i => q47 (q60.run (q256.run (q333.run i)))) q346 (@Rep.reidx _ q49 _ X _
          (@Rep.reidx _ q49 _ X _ (@Rep.reidx _ q49 _ X q47 q48 q60) q256) q333) :); have q350 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p I) _ q346 :); have q351 := (@Transfer.Prog.models_push q333.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) X) q78 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q333.run i))))))⟩, q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))⟩, q18 (q36.run (q46.run (q60.run (q256.run (q333.run i)))))⟩, q22
          (q36.run (q46.run (q60.run (q256.run (q333.run i)))))⟩, q47 (q60.run (q256.run (q333.run i)))⟩) (fun i => Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) q349 q350 :); have q352 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinLand._proof_1 qi1 z p I X q78) _ q351 :);
          have q353 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 _ q202 _ (fun i => Atlas.landInf (q47 (q60.run (q256.run (q333.run i)))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run
          (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) q348 q352 :); have q354 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
          (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 _ q332 _ q334 q353 q335 :); have q355 := (@Transfer.Prog.models_empty q333.stage :); have q356 := (Transfer.Prog.rep_read _ _ _ _ _ q336 _ q354 :); have q357 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ q337 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run
          (q333.run i))))))) (Atlas.landInf (q47 (q60.run (q256.run (q333.run i)))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run
          (q46.run (q60.run (q256.run (q333.run i)))))))) (q334 i)) q355 q356 :); have q358 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q332) _ (@Transfer.Prog.models_push _ _ _ q31 _ q332 _ q334 q345 q335) :);
          have q359 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq q332) _ (fun i => (Atlas.Chip.cell (q334 i)).b) q357 q358 :); have q360 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q338 _ (fun i => Atlas.len
          (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) (Atlas.landInf (q47 (q60.run
          (q256.run (q333.run i)))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run (q333.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) (q22 (q36.run (q46.run (q60.run (q256.run (q333.run i))))))))
          (q334 i) / (Atlas.Chip.cell (q334 i)).b) (@Transfer.Prog.models_empty q333.stage) (Transfer.Prog.rep_read _ _ _ _ _ q340 _ q359) :); have q361 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q355 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q65 q256) q333)) :); have q362 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q181 _ (fun i => Nat.cast
          (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))).K)) q355 q361 :); have q363 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q182 _ (fun i => Nat.card (q50 (q60.run (q256.run
          (q333.run i))))) q355 (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 q52) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q24 _ q52 _ _ q355 (@Rep.reidx _ q24 _ _ _ (Rep.reidx (Rep.reidx q51 q60) q256) q333))) :);
          have q364 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q182) _ q363 :); have q365 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q183 _ (fun i => Nat.cast (Nat.card (q50 (q60.run (q256.run
          (q333.run i)))))) q362 q364 :); have q366 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q181 q183) _ q365 :); have q367 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q184 _ (fun i => Nat.cast
          (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run (q333.run i)))))) q355 q366 :); have q368 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) q367 (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ q355 (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q333))) :); have q369 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q184 q180) _ q368 :); have q370 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run (q333.run i))))) * Nat.cast (q8 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) q355 q369 :); have q371 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run
          (q333.run i)))))))) q370 (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q355 (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q333))) :);
          have q372 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q180) _ q371 :); have q373 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q84 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q333.run i))))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run (q333.run i))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q333.run i))))))) * Nat.cast (q8 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q333.run i)))))))) q360 q372 :); (Transfer.Prog.rep_read _ _ _ _ _ q339 _ q373 :) :); have q376 := (opackOn_rep q31 _ (density z q76 q202) _ _ (fun i x => Atlas.len (Atlas.sea (q18 (q36.run
          (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (q47 (q60.run (q256.run i))) (Atlas.earth (q18 (q36.run (q46.run
          (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run
          (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) q268
          (@Transfer.tr_std q256.stage Type ℝ) q375 q259 :); have q377 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q324 _ q331 _ (fun i x => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run
          (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf (q47 (q60.run (q256.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run
          (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run
          (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) q271 q376 :); have q378 := (Transfer.Prog.rep_read _ _ _ _ _
          (@eval._proof_1 q31 q258 q331) _ q377 :); have q379 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q328 _ (fun i => (Atlas.measure (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q256.run i)))))))).eval fun x => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.landInf
          (q47 (q60.run (q256.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run
          (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) (@Transfer.Prog.models_empty q256.stage) q378 :); have q380 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ I _ (fun i => q22
          (q36.run (q46.run (q60.run (q256.run i))))) q267 (Rep.reidx q93 q256) :); have q381 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _ q380 :); have q382 := (@Transfer.Prog.models_push q256.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q49 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q24 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q12 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) I) q76 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))⟩, q8 (q17.run
          (q36.run (q46.run (q60.run (q256.run i)))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))⟩, q18 (q36.run (q46.run (q60.run (q256.run i))))⟩, q22 (q36.run (q46.run (q60.run (q256.run i))))⟩) (fun i => Atlas.sea (q18
          (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) q380 q381 :); have q383 := (Transfer.Prog.rep_read _ _ _ _ _
          (@earth._proof_1 qi1 z p I) _ q380 :); have q384 := (@Transfer.Prog.models_push q256.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q49 q77 q78 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))⟩, q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))⟩, q8 (q17.run (q36.run (q46.run (q60.run
          (q256.run i)))))⟩, q10 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))⟩, q18 (q36.run (q46.run (q60.run (q256.run i))))⟩, q22 (q36.run (q46.run (q60.run (q256.run i))))⟩, Atlas.sea (q18 (q36.run (q46.run (q60.run
          (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))⟩) (fun i => Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run
          (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) q382 q383 :); have q385 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 _ w _ (fun i => q61 (q256.run i)) q384
          (@Rep.reidx _ q31 _ w q61 q62 q256) :); have q386 := (@Transfer.Prog.models_empty q256.stage :); have q387 := (Transfer.Prog.rep_read _ _ _ _ _ q223 _ q385 :); have q388 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q224 _
          (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.earth (q18 (q36.run (q46.run
          (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (q61 (q256.run i))) q386 q387 :); have q389 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Cell.freq._proof_1 qi1 z p w) _ (@Transfer.Prog.models_push _ _ _ q31 _ w _ _ q267 (@Rep.reidx _ q31 _ w q61 q62 q256)) :); have q390 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq w) _ (fun i => (Atlas.Chip.cell
          (q61 (q256.run i))).b) q388 q389 :); have q391 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q225 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q256.run i)))))) (q61 (q256.run i)) / (Atlas.Chip.cell (q61 (q256.run i))).b) (@Transfer.Prog.models_empty q256.stage) (Transfer.Prog.rep_read _ _ _ _ _ q227 _ q390) :); have q392 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q386 (@Rep.reidx _ q4 _ _ _ q65 q256)) :); have q393 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q181 _ (fun i => Nat.cast (Module.finrank ℚ (q2
          (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K)) q386 q392 :); have q394 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q182 _ (fun i => Nat.card (q50 (q60.run (q256.run i)))) q386
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 q52) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q24 _ q52 _ _ q386 (Rep.reidx (Rep.reidx q51 q60) q256))) :); have q395 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q182) _ q394 :); have q396 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q183 _ (fun i => Nat.cast (Nat.card (q50 (q60.run (q256.run i))))) q393 q395 :);
          have q397 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q181 q183) _ q396 :); have q398 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q184 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i))))) q386 q397 :); have q399 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run (q36.run
          (q46.run (q60.run (q256.run i))))))) q398 (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q386 (Rep.reidx q63 q256))) :);
          have q400 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q184 q180) _ q399 :); have q401 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
          (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) q386 q400 :); have q402 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ q180 _ (fun i => Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) q401 (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ q386 (Rep.reidx q63 q256))) :); have q403 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q180) _ q402 :); have q404 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q84 _
          (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast
          (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) q391 q403 :); have q405 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ M _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run
          (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run
          (q46.run (q60.run (q256.run i)))))) (q61 (q256.run i)) / (Atlas.Chip.cell (q61 (q256.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run
          (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) (@Transfer.Prog.models_empty q256.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q226 _ q404) :); have q431 := (fun (q407 : Obj.El q31) (q408 : Reidx q256.stage) (q409 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q36.run (q46.run (q60.run (q256.run (q408.run i))))) (q6
          (q17.run (q36.run (q46.run (q60.run (q256.run (q408.run i))))))))) (q410 : Rep q408.stage q407 q409) => have q411 := (@ite_internal q12 (q407 ∈ f) (propDecidable (q407 ∈ f)) 1 0 :); have q412 := (Transfer.Prog.models_push _
          (fun ρ => Type) q24 _ q12 _ (fun i => ℝ) (@Transfer.Prog.models_empty q408.stage) (@Transfer.tr_std q408.stage Type ℝ) :); have q413 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q36.run
          (q46.run (q60.run (q256.run (q408.run i))))))) (@Transfer.Prog.models_empty q408.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q65 q256) q408) :); have q414 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q36.run (q46.run (q60.run (q256.run (q408.run i))))))) q413 (Rep.reidx (Rep.reidx q64 q256) q408) :); have q415 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q8 (q17.run (q36.run (q46.run (q60.run (q256.run (q408.run i))))))) q414 (@Rep.reidx _ _ _ _ _ (Rep.reidx q63 q256) q408) :); have q416 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
          (q36.run (q46.run (q60.run (q256.run (q408.run i))))))) q415 (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx q56 q60) q256) q408) :); have q417 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q36.run (q46.run (q60.run (q256.run (q408.run i)))))) q416 (@Rep.reidx _ q20 _ q21 _ q266 q408) :); have q418 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q417 :); have q419 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q31 _ (fun i => Atlas.Chip (q18 (q36.run (q46.run (q60.run (q256.run (q408.run i))))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q256.run (q408.run i))))))))) (@Transfer.Prog.models_empty q408.stage) q418 :); have q420 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q33 _ (fun i => Prop) q419 (@Transfer.tr_std q408.stage Type Prop) :);
          have q421 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q37 q38 q46) q60) q256) q408 :); have q422 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q31 q33) _ f _ (fun i => q37 (q46.run
          (q60.run (q256.run (q408.run i))))) q420 q421 :); have q423 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ q407 _ q409 q422 q410 :); have q424 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q31 q33 f q407) _ q423 :); have q425 := (Transfer.Prog.models_push _ (fun ρ => Prop) q33 _ (ieval f q407) _ (fun i => q37 (q46.run (q60.run (q256.run (q408.run i)))) (q409 i))
          (@Transfer.Prog.models_empty q408.stage) q424 :); have q426 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q425 :); have q427 := (Transfer.Prog.models_push _ (fun ρ => Prop) q33 _ (truthData (q407 ∈ f)) _ (fun i => q37
          (q46.run (q60.run (q256.run (q408.run i)))) (q409 i)) q412 (Transfer.rep_truthData (q407 ∈ f) _ q426) :); have q428 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q12 _ 1 _ (fun i => 1) q427 (@Transfer.tr_std q408.stage ℝ 1) :);
          have q429 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q12 _ 0 _ (fun i => 0) q428 (@Transfer.tr_std q408.stage ℝ 0) :); have q430 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q12 (truthData
          (q407 ∈ f)) 1 0) _ q429 :); (Transfer.rep_rewrite _ _ _ q411 _ _ q430 :) :); have q432 := (opackOn_rep q31 _ (shade z f) _ _ (fun i x => if q37 (q46.run (q60.run (q256.run i))) x then 1 else 0) q268
          (@Transfer.tr_std q256.stage Type ℝ) q431 q259 :); have q433 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q324 _ q406 _ (fun i x => if q37 (q46.run (q60.run (q256.run i))) x then 1 else 0) q271 q432 :);
          have q434 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q31 q258 q406) _ q433 :); have q435 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q329 _ (fun i => (Atlas.measure (q18 (q36.run (q46.run (q60.run (q256.run i))))
          (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))).eval fun x => if q37 (q46.run (q60.run (q256.run i))) x then 1 else 0) q405 q434 :); have q436 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul M q329) _ q435 :); have q437 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q330 _ (fun i => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run
          (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run
          (q60.run (q256.run i)))))) (q61 (q256.run i)) / (Atlas.Chip.cell (q61 (q256.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run
          (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) * (Atlas.measure (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6
          (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))).eval fun x => if q37 (q46.run (q60.run (q256.run i))) x then 1 else 0) q379 q436 :); have q438 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q328 q330) _ q437 :); have q439 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (q328 + q330) _ (fun i => ((Atlas.measure (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run
          (q46.run (q60.run (q256.run i)))))))).eval fun x => Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i))))))
          (Atlas.landInf (q47 (q60.run (q256.run i))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run
          (q256.run i))))))) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run (q46.run
          (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))) + Atlas.len (Atlas.sea (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))))
          (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (Atlas.earth (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) (q22 (q36.run (q46.run (q60.run (q256.run i)))))) (q61
          (q256.run i)) / (Atlas.Chip.cell (q61 (q256.run i))).b / (Nat.cast (Module.finrank ℚ (q2 (q17.run (q36.run (q46.run (q60.run (q256.run i)))))).K) * Nat.cast (Nat.card (q50 (q60.run (q256.run i)))) * Nat.cast (q8 (q17.run (q36.run
          (q46.run (q60.run (q256.run i)))))) * Nat.cast (q8 (q17.run (q36.run (q46.run (q60.run (q256.run i))))))) * (Atlas.measure (q18 (q36.run (q46.run (q60.run (q256.run i)))) (q6 (q17.run (q36.run (q46.run (q60.run
          (q256.run i)))))))).eval fun x => if q37 (q46.run (q60.run (q256.run i))) x then 1 else 0) q327 q438 :); have q440 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q439 :); have q442 := (fun (q441 : ShelfModel.Sample) =>
          q0 _ _ _ _ _ _ _ (q257 q441) :); (Transfer.doneBase q256.stage _ (Transfer.finish _ _ q440 q442) :) :); (Transfer.dischargeProof _ _ _ b _ q255 q444 :) :); (Transfer.discharge _ _ q31 _ _ q59 q445 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage (Type 1) Type) q446 :) :); (Transfer.discharge _ _ q49 _ _ q45 q448 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q35 q449 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q17.stage (Type 1) Type) q450 :) :); (Transfer.discharge _ _ q20 _ _ q16 q452 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q453 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q455 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q457 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q459 :)
        exact Transfer.doneClose _ _ q461); rename_i qc0; clear p I dry_widen qc0 _hp mi f h X w k M m b; intro capture p capture capture capture I f X capture w b)
    rw [← FMeasure.eval_mul, ← FMeasure.eval_add]
    exact FMeasure.mono_on _ (fun c _ => b c)
  have pos : 0 ≤ M := z.density_nonneg ..
  unfold Dry at h; (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _
                    let q2 := Scale.v z.G
                    let q3 := vol z (sea z) (widen z X f ⊓ earth z)
                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                    let q7 := heval (cloud z p) (shade z f)
                    let q8 := Tropic.Step.one q6
                    let q9 := q3 - vol z (sea z) (X ⊓ earth z)
                    let q10 := max q9 0
                    let q11 := Tropic.Op.sub q6 q10 (Tropic.Step.zero q6)
                    let q12 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => max (q7 - 0) 0) fun h => q8) (Tropic.fork q6 2 (fun h => q10) fun h => M))
                                                       (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => M * q7) (Tropic.fork q6 6 (fun h => q11) fun h => q7 - 0))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h =>
                      Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 (max (q7 - 0) 0) (q7 - 0)) (Tropic.fork q6 10 (fun h => q9) fun h => vol z (sea z) (X ⊓ earth z))) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q3) fun h =>
                      Tropic.Op.sub q6 q10 q9) (Tropic.fork q6 14 (fun h => vol z (sea z) (X ⊓ earth z) + M * q7) fun h => Tropic.Op.sub q6 q3 (vol z (sea z) (X ⊓ earth z) + M * q7)))) }
                    have q13 := Tropic.spot_intro q6 q12 8 (Tropic.Step.zero q6) 21 rfl rfl
                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 7 (q7 - 0) 21 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q6 q12 4 q7 21 rfl rfl) (Tropic.Op.subRow q6 q7 (Tropic.Step.zero q6))
                    have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 9 _ 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 7 (q7 - 0) 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 0 _ 21 rfl rfl)
                      (@Tropic.Op.subRow q6 _ _))
                    have q16 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                    have q17 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                    have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q13 (Tropic.Step.of_zero _ _ true q17)
                    have q19 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q18
                    have q21 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q12 9 _ 21 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                    have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q9 _ (@Tropic.spot_intro q6 q12 10 q9 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 11 _ 21 rfl rfl) q3 _
                      (@Tropic.spot_intro q6 q12 12 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 13 _ 21 rfl rfl) q9 _ (@Tropic.spot_intro q6 q12 10 q9 21 rfl rfl) q10 _
                      (@Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) (@Tropic.Op.subRow q6 q10 q9))
                    have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q11 _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) _ _ q13 q10 _ (@Tropic.spot_intro q6 q12 2 q10 21 rfl rfl)
                      (@Tropic.Op.subRow q6 q10 _))) _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 11 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 5 _ 21 rfl rfl) _ _
                      (@Tropic.spot_intro q6 q12 14 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 15 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 14 _ 21 rfl rfl) q3 _
                      (@Tropic.spot_intro q6 q12 12 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
                    have q27 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                    have q28 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q13 (Tropic.Step.of_zero _ _ false q17)
                    have q29 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 21 8)) q28
                    have q31 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q11 _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) _ _ q13 q10 _ (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl)
                      (@Tropic.Op.subRow q6 q10 _)))
                    have q32 := Tropic.Lin.ofGood _ _ false q10 false _ _ q13 rfl
                    have q38 := And.right (And.right (Settings.gaps z.toSettings))
                    have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.u) z.bar q8) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                    have q40 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q8 (And.left (And.right q38)) (Tropic.Step.cmp_z _ _ _ _ q39)
                    have q47 := Tropic.spot_intro q6 q12 15 (Tropic.Op.sub q6 q3 (vol z (sea z) (X ⊓ earth z) + M * q7)) 21 rfl rfl
                    have q48 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (vol z (sea z) (X ⊓ earth z) + M * q7))) (@Tropic.Op.leSub q6 q3 _) l
                    let q69 := Tropic.Step.two q6
                    have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q12 1 q8 21 rfl rfl)
                    have q73 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q72)
                    have q85 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1))) 21 rfl rfl
                    have q91 := Tropic.spot_intro q6 q12 0 (max (q7 - 0) 0) 21 rfl rfl
                    have q92 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q8 (max (q7 - 0) 0)) (@Iff.refl _) h
                    have q93 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))))) 21 rfl rfl
                    have q95 := fun (q1 : ¬AlmostLE q2 q3 (vol z (sea z) (X ⊓ earth z))) => have q37 := (fun (q36 : ¬Tropic.Cmp q6 q2 q8 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
                      (byContradiction q37) q40 :); have q43 := (fun (q30 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q9)) => have q33 := (Tropic.Op.maxComp q6 q9 (Tropic.Step.zero q6) q30 :);
                      have q34 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q32 (Tropic.Pack.spot
                      (Nat.pow 21 6)) q34 :); (Tropic.Lin.finish q6 q12 false q10 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))))
                      (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q41 :) :); have q44 := (Tropic.Step.of_zero _ _ true (byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                      (@Tropic.spot_intro q6 q12 13 _ 21 rfl rfl) q44 :); have q56 := (fun (q51 : Tropic.Good q6 true true q11) => have q52 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q6 q9 (Tropic.Step.zero q6)) q51 :);
                      have q53 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q32 (Tropic.Pack.spot
                      (Nat.pow 21 6)) q53 :); (Tropic.Lin.finish q6 q12 false q10 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))))
                      (Tropic.Lin.plus _ _ _ _ _ q31 _ q54) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q41 :) :); have q58 := (fun (q24 : ¬Tropic.Promo q6 true q11 (M * q7)) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (@Tropic.spot_intro q6 q12 5 _ 21 rfl rfl) q24 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
                      (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q47 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q45 _ q49 :); (Tropic.Lin.finish q6 q12 true q11 true (Tropic.Pack.spot
                      (Nat.pow 21 6)) (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 10)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))))
                      (Tropic.Lin.plus _ _ _ _ _ q29 _ q50) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q56 :) :); have q61 := (fun (q23 : Tropic.Good q6 true true q7) => have q59 := (Tropic.Step.prod_sign q6 M q7
                      (M * q7) rfl false true pos q23 :); (Tropic.Step.promo_sign _ _ _ _ (byContradiction q58) q59 :) :); have q63 := (fun (q4 : ¬Tropic.Promo q6 true q7 (max (q7 - 0) 0)) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (@Tropic.spot_intro q6 q12 0 _ 21 rfl rfl) q4 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q20 (Tropic.Pack.spot (Nat.pow 21 9)) q21 :);
                      (Tropic.Lin.finish q6 q12 true q7 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro q6 _ 4 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                      (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
                      (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q63) :); have q68 := (fun
                      (q66 : Tropic.Good q6 false false q11) => Tropic.Lin.finish q6 q12 false q10 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
                      (Nat.pow 21 6)))) (@Tropic.Lin.plus q6 q12 _ q10 _ q31 _ (@Tropic.Lin.plus q6 q12 _ q10 _ q32 _ (@Tropic.Lin.ofGood q6 q12 _ q10 _ q11 _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) q66))) 0
                      (@Tropic.checked q6 q12 _ 21 rfl rfl) q41 :); have q71 := (fun (q65 : Tropic.Good q6 false false q7) => Tropic.Step.cmp_link _ q69 _ _ (@Tropic.Step.promo_cmp q6 q11 _ _ (byContradiction q58)) q68
                      (@Tropic.Step.prod_right q6 M q7 _ rfl q65) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) (byContradiction q37) q40
                      (Tropic.Mag.rootMark q6 q2) :); have q75 := (Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.ofMul q6 q12 M _ (@Tropic.spot_intro q6 q12 3 M 21 rfl rfl) q7 _ (Tropic.spot_intro q6 q12 4 q7 21 rfl rfl) _ _
                      (@Tropic.spot_intro q6 q12 5 _ 21 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q69 q11 _ (@Tropic.Step.promo_cmp q6 q11 _ _ (byContradiction q58)) q68)) :); have q76 := (Tropic.Mag.plus _ _ _ _ q73 _
                      (Tropic.Mag.plus _ _ _ _ q74 _ q75) :); have q79 := (fun (q77 : Tropic.Good q6 false false M) => Tropic.Step.cmp_link _ q69 _ _ (@Tropic.Step.promo_cmp q6 q11 _ _ (byContradiction q58)) q68
                      (@Tropic.Step.prod_left q6 M q7 _ rfl q77) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 M 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 21 rfl rfl) m q79 (Tropic.Mag.rootMark q6 q2) :);
                      have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q6 q12 q2 q69 q11 _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 5 _ 21 rfl rfl) (@Tropic.Step.promo_cmp q6 q11 _ _
                      (byContradiction q58)) q68 (@Tropic.Mag.twoMark q6 q2)) :); have q87 := (fun (q82 : ¬Tropic.Cmp q6 q69 q10 q11) => have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                      (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q32 (Tropic.Pack.spot (Nat.pow 21 6)) q83 :); (Tropic.Lin.finish q6 q12 false q10 false
                      (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 8)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q84) 0 q85 q41 :) :);
                      have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 6 q11 21 rfl rfl) (byContradiction q87) q41 (Tropic.Mag.twoMark q6 q2) :);
                      have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q12 q2 q69 q7 _ (Tropic.spot_intro q6 q12 4 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 0 _ 21 rfl rfl) q64 q71 (@Tropic.Mag.twoMark q6 q2)) _ q88 :);
                      have q90 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q81 _ q89) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ q91 _ _ (Tropic.spot_intro q6 q12 1 q8 21 rfl rfl) q92
                      (Tropic.Step.cmp_link _ q69 _ _ q64 q71) _ q90 q93 :); (Tropic.Mag.finish _ _ q94 :)
                    exact byContradiction q95)

end Params
end OAI.NumberTheory.RankCircuits.Square
