-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Dye

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A} {I : Type}

def left : A.Rod (I ⊕ I) I := fun _ => {
  toFun := fun x => x ∘ Sum.inl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
}

def right : A.Rod (I ⊕ I) I := fun _ => {
  toFun := fun x => x ∘ Sum.inr
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
}

end Atlas
end

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {c : z.Cell p}

def left : z.Rod p z.twin z.L := Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × Type) (fun ρ => Atlas.Rod ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) ((delta% ρ.2) ⊕ (delta% ρ.2)) (delta% ρ.2)) (fun ρ => Atlas.left) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z.toParams)
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z.toParams)) (delta% z.toSettings.12)) (rods z.toParams p (twin z.toParams) z.L) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 _
                                      let q4 := z.toParams
                                      let q18 := atlases q4
                                      let q19 := maps q4
                                      let q22 := q4.L
                                      let q29 := twin q4
                                      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                        (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q41 := (fun (q7 : ShelfModel.Sample → ℕ)
                                        (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q39 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) =>
                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :);
                                        have q38 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) =>
                                        have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15) :);
                                        have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25
                                        (@Rep.reidx q1 _ _ _ q9 q10 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q36 := (fun
                                        (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q20 q27 q21 :);
                                        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q20 (@Transfer.Prog.models_empty q15.stage) q21 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.2 ⊕ ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i => q20 i ⊕ q20 i) q27 q31 :); have q33 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20 q32 q21 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q33 :);
                                        have q35 := (@Transfer.Prog.fits q15.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                        Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.left) (Transfer.Prog.push
                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22)
                                        (rods q4 p q29 q22) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run i)⟩, q5 (q15.run i)⟩, q7 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩, q20 i⟩) q28 q34 :); (Transfer.doneBase q15.stage _ q35 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q36 :) :); (Transfer.discharge _ _ q18 _ _ q14 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                        (@Transfer.tr_std q1 Type ℝ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q43 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q45 :)
                                      exact Transfer.doneClose _ _ q47))

@[simp] lemma left_zip (x y : z.yarn c) : z.left.hit
  (z.zip x y) = x := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {c : Atlas.Chip (capture_3 p)} (capture_4 : Type)
                           (x y : Atlas.Chip.Vec c capture_4), Atlas.Rod.hit Atlas.left (Atlas.zip x y) = x from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1 _
                                                                               let q4 := z.toParams
                                                                               let q18 := atlases q4
                                                                               let q19 := maps q4
                                                                               let q29 := chip q4 p
                                                                               let q32 := q4.L
                                                                               let q44 := yarn q4 c
                                                                               let q56 := twin q4
                                                                               let q57 := zip q4 x y
                                                                               have q58 := @Rod.hit._proof_1 qi1 q4 p q56 q32 c (left z) q57
                                                                               let q100 := rods q4 p q56 q32
                                                                               have q113 := fun (q71 : ShelfModel.Stage) => have q111 := (fun (q72 : ShelfModel.Sample → StationField) (q73 : Rep q71 q4.k q72) =>
                                                                                 have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q72 (@Transfer.Prog.models_empty q71) q73 :); have q109 := (fun
                                                                                 (q74 : ShelfModel.Sample → Nat.Primes) (q75 : Rep q71 p q74) => have q107 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q71 q4.n q76) =>
                                                                                 have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q76 q80 q77 :); have q105 := (fun (q78 : ShelfModel.Sample → ℝ)
                                                                                 (q79 : Rep q71 q4.bar q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q78 q81 q79 :);
                                                                                 have q83 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q82 :); have q104 := (fun (q84 : Reidx q71)
                                                                                 (q85 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q72 (q84.run i)) p (q76 (q84.run i)) (q78 (q84.run i))) (q86 : Rep q84.stage q19 q85) =>
                                                                                 have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q72 (q84.run i))
                                                                                 (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx q71 _ _ _ q72 q73 q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                 (fun i => q74 (q84.run i)) q89 (Rep.reidx q75 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q76 (q84.run i)) q90
                                                                                 (Rep.reidx q77 q84) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q78 (q84.run i)) q91
                                                                                 (@Rep.reidx q71 _ _ _ q78 q79 q84) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q85 q92 q86 :); have q102 := (fun (q87 : ShelfModel.Sample → Type) (q88 : Rep q84.stage q32 q87) =>
                                                                                 have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q87 q93 q88 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Type) (GermKit.U.standard Type) _ q4.L _ q87 (@Transfer.Prog.models_empty q84.stage) q88 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.2 ⊕ ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q56 _ (fun i => q87 i ⊕ q87 i) q93 q96 :);
                                                                                 have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ q87 q97 q88 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q98 :); have q101 := (@Transfer.Prog.fits q84.stage
                                                                                 ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                 Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.left) (Transfer.Prog.push
                                                                                 ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
                                                                                 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                                 Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q32) q100
                                                                                 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q72 (q84.run i)⟩, q74 (q84.run i)⟩, q76 (q84.run i)⟩, q78 (q84.run i)⟩, q85 i⟩, q87 i⟩) q94 q99 :);
                                                                                 (Transfer.doneBase q84.stage _ q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage (Type 1) Type) q102 :) :);
                                                                                 (Transfer.discharge _ _ q18 _ _ q83 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℝ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                 (@Transfer.tr_std q71 Type ℕ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type Nat.Primes) q109 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 1) StationField) q111 :)
                                                                               have q144 := fun (q1 : ShelfModel.Stage) => have q142 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) =>
                                                                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q140 := (fun
                                                                                 (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q138 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) =>
                                                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q136 := (fun (q9 : ShelfModel.Sample → ℝ)
                                                                                 (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _
                                                                                 (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q135 := (fun (q15 : Reidx q1)
                                                                                 (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) =>
                                                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i))
                                                                                 (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                 (fun i => q5 (q15.run i)) q20 (Rep.reidx q6 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q21
                                                                                 (Rep.reidx q8 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q22
                                                                                 (@Rep.reidx q1 _ _ _ q9 q10 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                                 (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q134 := (fun (q26 : Reidx q15.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q26.run i) (q5 (q15.run
                                                                                 (q26.run i))))) (q28 : Rep q26.stage c q27) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2
                                                                                 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q26) :);
                                                                                 have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q26.run i))) q33 (Rep.reidx (Rep.reidx q6 q15) q26) :);
                                                                                 have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q26.run i))) q34 (@Rep.reidx _ _ _ _ _
                                                                                 (Rep.reidx q8 q15) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q26.run i))) q35
                                                                                 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q26) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q26.run i)) q36 (@Rep.reidx _ q18 _ q19 q16 q17 q26) :);
                                                                                 have q38 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q29 _ c _ q27 q37 q28 :); have q132 := (fun (q30 : ShelfModel.Sample → Type)
                                                                                 (q31 : Rep q26.stage q32 q30) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ q30 q38 q31 :);
                                                                                 have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q39 :); have q131 := (fun (q41 : Reidx q26.stage)
                                                                                 (q42 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q27 (q41.run i)) (q30 (q41.run i))) (q43 : Rep q41.stage x q42) => have q45 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q26.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
                                                                                 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q26) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q26.run (q41.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q26) q41) :);
                                                                                 have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q26.run (q41.run i)))) q46 (@Rep.reidx _ _ _ _ _
                                                                                 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q26) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run
                                                                                 (q26.run (q41.run i)))) q47 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q26) q41) :); have q49 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q26.run (q41.run i))) q48 (@Rep.reidx _ q18 _ q19 _
                                                                                 (@Rep.reidx _ q18 _ q19 q16 q17 q26) q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q29 _ c _ (fun i => q27
                                                                                 (q41.run i)) q49 (@Rep.reidx _ q29 _ c q27 q28 q41) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ (fun i =>
                                                                                 q30 (q41.run i)) q50 (@Rep.reidx _ _ _ _ q30 q31 q41) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q51 :);
                                                                                 have q130 := (fun (q53 : Reidx q41.stage) (q54 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q27 (q41.run (q53.run i))) (q30 (q41.run (q53.run i))))
                                                                                 (q55 : Rep q53.stage y q54) => have q59 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q26) q41) q53 :);
                                                                                 have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q26.run (q41.run (q53.run i)))))
                                                                                 (@Transfer.Prog.models_empty q53.stage) q59 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q26) q41) q53 :);
                                                                                 have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q26.run (q41.run (q53.run i))))) q60 q61 :);
                                                                                 have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q26.run (q41.run (q53.run i))))) q62 (@Rep.reidx _ _ _ _ _
                                                                                 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q26) q41) q53) :); have q64 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                                                                                 (@Rep.reidx q1 _ _ _ q9 q10 q15) q26) q41) q53 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q26.run
                                                                                 (q41.run (q53.run i))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i =>
                                                                                 q16 (q26.run (q41.run (q53.run i)))) q65 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q26) q41) q53) :);
                                                                                 have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q30 (q41.run (q53.run i)))
                                                                                 (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q30 q31 q41) q53) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.2 ⊕ ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q56 _ (fun i => q30 (q41.run (q53.run i)) ⊕ q30
                                                                                 (q41.run (q53.run i))) q66 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ (fun i => q30 (q41.run
                                                                                 (q53.run i))) q69 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q30 q31 q41) q53) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (Transfer.doneClose _ _ q113) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q66 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q30 q31 q41) q53)) :);
                                                                                 have q115 := (@Transfer.Prog.models_push q53.stage
                                                                                 ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                 (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q100 (Transfer.Prog.push
                                                                                 ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                 ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
                                                                                 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                                 Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q56) q32)
                                                                                 (left z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run (q41.run (q53.run i))))⟩, q5 (q15.run (q26.run (q41.run (q53.run i))))⟩, q7 (q15.run (q26.run
                                                                                 (q41.run (q53.run i))))⟩, q9 (q15.run (q26.run (q41.run (q53.run i))))⟩, q16 (q26.run (q41.run (q53.run i)))⟩, q30 (q41.run (q53.run i)) ⊕ q30 (q41.run
                                                                                 (q53.run i))⟩, q30 (q41.run (q53.run i))⟩) (fun i => Atlas.left) q70 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                                 (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 _ c _ (fun i => q27 (q41.run (q53.run i))) q115 (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c q27 q28 q41) q53) :);
                                                                                 have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q30 (q41.run (q53.run i))) q66 (@Rep.reidx _ _ _ _ _
                                                                                 (@Rep.reidx _ _ _ _ q30 q31 q41) q53) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q29 _ c _ (fun i => q27 (q41.run
                                                                                 (q53.run i))) q117 (Rep.reidx (@Rep.reidx _ q29 _ c q27 q28 q41) q53) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Atlas.Chip.Vec ρ.2 ρ.1.2) q44 _ x _ (fun i => q42 (q53.run i)) q118 (@Rep.reidx _ q44 _ x q42 q43 q53) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ y _ q54 q119 q55 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@zip._proof_1 q4 qi1 p c x y) _ q120 :);
                                                                                 have q122 := (@Transfer.Prog.models_push q53.stage
                                                                                 ((ρ : (ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
                                                                                 (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec q4 c q56) (Transfer.Prog.push
                                                                                 ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
                                                                                 (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 (Transfer.Prog.push
                                                                                 ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                 (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q100 (Transfer.Prog.push
                                                                                 ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                 ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
                                                                                 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                                 Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q56) q32)
                                                                                 (left z)) c) q57 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run (q41.run (q53.run i))))⟩, q5 (q15.run (q26.run (q41.run (q53.run i))))⟩, q7 (q15.run
                                                                                 (q26.run (q41.run (q53.run i))))⟩, q9 (q15.run (q26.run (q41.run (q53.run i))))⟩, q16 (q26.run (q41.run (q53.run i)))⟩, q30 (q41.run (q53.run i)) ⊕ q30
                                                                                 (q41.run (q53.run i))⟩, q30 (q41.run (q53.run i))⟩, Atlas.left⟩, q27 (q41.run (q53.run i))⟩) (fun i => Atlas.zip (q42 (q53.run i)) (q54 i)) q116 q121 :);
                                                                                 have q123 := (Transfer.tr_eq _ _ (Rod.hit (left z) q57) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q122) (@Rep.reidx _ q44 _ x q42 q43 q53) :);
                                                                                 have q128 : (∀ (q124 : ShelfModel.Sample), Atlas.Rod.hit Atlas.left (Atlas.zip (q42 (q53.run q124)) (q54 q124)) = q42 (q53.run q124)) := (fun
                                                                                 (q124 : ShelfModel.Sample) => let q125 := (q41.run (q53.run q124) :); let q126 := (q15.run (q26.run q125) :); (@q0 (q2 q126) (q5 q126) (q7 q126) (q9 q126) (q16
                                                                                 (q26.run q125)) (q27 q125) (q30 q125) (q42 (q53.run q124)) (q54 q124) :) :); (Transfer.doneBase q53.stage _ (Transfer.finish _ _ q123 q128) :) :);
                                                                                 (Transfer.discharge _ _ q44 _ _ q52 q130 :) :); (Transfer.discharge _ _ q44 _ _ q40 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage
                                                                                 (Type 1) Type) q132 :) :); (Transfer.discharge _ _ q29 _ _ q25 q134 :) :); (Transfer.discharge _ _ q18 _ _ q14 q135 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                 (@Transfer.tr_std q1 Type ℝ) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                 (@Transfer.tr_std q1 Type Nat.Primes) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q142 :)
                                                                               exact Transfer.doneClose _ _ q144); clear p c left_zip x y; intro capture p capture capture capture c capture x y); rfl

lemma left_sea : (z.left (p := p)).Sends z.sea z.sea := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) ⦃c : Atlas.Chip (capture_3 p)⦄ ⦃x : Atlas.Chip.Vec c
     (capture_4 ⊕ capture_4)⦄, Atlas.landHas (Atlas.sea (capture_3 p) (capture_4 ⊕ capture_4)) x → Atlas.landHas (Atlas.sea (capture_3 p) capture_4) (Atlas.Rod.hit Atlas.left x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.toParams
      let q18 := atlases q4
      let q19 := maps q4
      let q22 := q4.L
      let q33 := chip q4 p
      let q40 := twin q4
      let q58 : (Land q4 p q40) := sea q4
      let q65 : (Land q4 p q22) := sea q4
      let q97 := rods q4 p q40 q22
      have q110 := fun (q68 : ShelfModel.Stage) => have q108 := (fun (q69 : ShelfModel.Sample → StationField) (q70 : Rep q68 q4.k q69) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q106 := (fun (q71 : ShelfModel.Sample → Nat.Primes) (q72 : Rep q68 p q71) => have q104 := (fun (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q68 q4.n q73) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q73 q77 q74 :); have q102 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q68 q4.bar q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ q75 q78 q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q79 :); have q101 := (fun (q81 : Reidx q68)
        (q82 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q69 (q81.run i)) p (q73 (q81.run i)) (q75 (q81.run i))) (q83 : Rep q81.stage q19 q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q4.k _ (fun i => q69 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q68 _ _ _ q69 q70 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q71
        (q81.run i)) q86 (Rep.reidx q72 q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q73 (q81.run i)) q87 (Rep.reidx q74 q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q75 (q81.run i)) q88 (@Rep.reidx q68 _ _ _ q75 q76 q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q82 q89 q83 :);
        have q99 := (fun (q84 : ShelfModel.Sample → Type) (q85 : Rep q81.stage q22 q84) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 q90 q85 :); have q92 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 (@Transfer.Prog.models_empty q81.stage) q85 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q40 _ (fun i => q84 i ⊕ q84 i) q90 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q84 q94 q85 :); have q96 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q95 :); have q98 := (@Transfer.Prog.fits q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.left)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q97 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q69 (q81.run i)⟩, q71 (q81.run i)⟩, q73 (q81.run i)⟩, q75 (q81.run i)⟩, q82 i⟩, q84 i⟩) q91 q96 :);
        (Transfer.doneBase q81.stage _ q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ q18 _ _ q80 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℝ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Nat.Primes) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) StationField) q108 :)
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q134 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q132 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q130 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q129 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7
        (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q27 :);
        have q127 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q121 : (∀ (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i))))), Rep q30.stage q29 q31 → Transfer.Tr q30.stage (∀ (x : NSA.Obj.El (vec q4 q29 q40)), Land.Holds q58 x → Land.Holds q65 (Rod.hit
                                                                                              (left z) x)) fun i => ∀ (y : Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))), Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) y → Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i)))
                                                                                              (Atlas.Rod.hit Atlas.left y)) := (fun (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5
        (q15.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q6 q15) q30) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run i))) q35 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run i))) q36 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) q33 _ q29 _ q31 q38 q32 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => q20 (q30.run i) ⊕ q20 (q30.run i)) q39 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ q20 q21 q30))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q41 :);
        let q44 := (vec q4 q29 q40 :); have q119 := (fun (q43 : NSA.Obj.El q44) (q45 : Reidx q30.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q45.run i)) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))))
        (q47 : Rep q45.stage q43 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run (q45.run i)))) q48 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q15) q30) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run (q45.run i)))) q49 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q8 q15) q30) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run (q45.run i)))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q45.run i))) q51 (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q30) q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q20 (q30.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _
        (fun i => q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))) q52 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q55
        (@Rep.reidx _ q33 _ q29 q31 q32 q45) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 q4 p q40) _ q55 :); have q59 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q40) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q29) q58 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.sea (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run
        (q45.run i))))) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i)))) q56 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ q43 _ q46 q59 q47 :);
        have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q62 (Rep.reidx q32 q45) :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 q4 p q22) _ q62 :); have q66 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.sea (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20 (q30.run
        (q45.run i)))) q63 q64 :); have q67 := (@Rod.hit._proof_1 qi1 q4 p q40 q22 q29 (left z) q43 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q55 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q113 := (@Transfer.Prog.models_push q45.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q97
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q22) (left z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩) (fun i => Atlas.left) q112 q111 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q113 (Rep.reidx q32 q45) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) q44 _ q43 _ q46 q114 q47 :); have q116 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec q4 q29 q22) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65) (Rod.hit (left z) q43) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7
        (q15.run (q30.run (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩, Atlas.sea (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20
        (q30.run (q45.run i)))⟩) (fun i => Atlas.Rod.hit Atlas.left (q46 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q115) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q116 :); (Transfer.tr_arrow
        (Land.Holds q58 q43) (Land.Holds q65 (Rod.hit (left z) q43)) _ _ q61 q117 :) :); (@Transfer.tr_all q30.stage q44 (fun i => Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))) (fun ⦃x⦄ => Land.Holds q58 x → Land.Holds q65
        (Rod.hit (left z) x)) (fun i ⦃x⦄ => Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) x → Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20
        (q30.run i))) (Atlas.Rod.hit Atlas.left x)) q42 q119 :) :); have q122 := (Transfer.tr_all q33 _ (fun ⦃c⦄ => ∀ ⦃x : NSA.Obj.El (vec q4 c q40)⦄, Land.Holds q58 x → Land.Holds q65 (Rod.hit (left z) x)) (fun i ⦃c⦄ =>
        ∀ ⦃x : Atlas.Chip.Vec c (q20 i ⊕ q20 i)⦄, Atlas.landHas (Atlas.sea (q16 i (q5 (q15.run i))) (q20 i ⊕ q20 i)) x → Atlas.landHas (Atlas.sea (q16 i (q5 (q15.run i))) (q20 i)) (Atlas.Rod.hit Atlas.left x)) q28 q121 :); have q125 := (fun
        (q123 : ShelfModel.Sample) => @q0 (q2 (q15.run q123)) (q5 (q15.run q123)) (q7 (q15.run q123)) (q9 (q15.run q123)) (q16 q123) (q20 q123) :); have q126 := (Transfer.finish (Rod.Sends (left z) q58 q65) _ q122 q125 :);
        (Transfer.doneBase q15.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ q18 _ _ q14 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q134 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q136 :)
      exact Transfer.doneClose _ _ q138); clear p left_sea; intro capture p capture capture capture capture); exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inl i))
lemma left_earth : (z.left (p := p)).Sends z.earth z.earth := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) ⦃c : Atlas.Chip (capture_3 p)⦄ ⦃x : Atlas.Chip.Vec c
     (capture_4 ⊕ capture_4)⦄, Atlas.landHas (Atlas.earth (capture_3 p) (capture_4 ⊕ capture_4)) x → Atlas.landHas (Atlas.earth (capture_3 p) capture_4) (Atlas.Rod.hit Atlas.left x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.toParams
      let q18 := atlases q4
      let q19 := maps q4
      let q22 := q4.L
      let q33 := chip q4 p
      let q40 := twin q4
      let q58 : (Land q4 p q40) := earth q4
      let q65 : (Land q4 p q22) := earth q4
      let q97 := rods q4 p q40 q22
      have q110 := fun (q68 : ShelfModel.Stage) => have q108 := (fun (q69 : ShelfModel.Sample → StationField) (q70 : Rep q68 q4.k q69) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q106 := (fun (q71 : ShelfModel.Sample → Nat.Primes) (q72 : Rep q68 p q71) => have q104 := (fun (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q68 q4.n q73) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q73 q77 q74 :); have q102 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q68 q4.bar q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ q75 q78 q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q79 :); have q101 := (fun (q81 : Reidx q68)
        (q82 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q69 (q81.run i)) p (q73 (q81.run i)) (q75 (q81.run i))) (q83 : Rep q81.stage q19 q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q4.k _ (fun i => q69 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q68 _ _ _ q69 q70 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q71
        (q81.run i)) q86 (Rep.reidx q72 q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q73 (q81.run i)) q87 (Rep.reidx q74 q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q75 (q81.run i)) q88 (@Rep.reidx q68 _ _ _ q75 q76 q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q82 q89 q83 :);
        have q99 := (fun (q84 : ShelfModel.Sample → Type) (q85 : Rep q81.stage q22 q84) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 q90 q85 :); have q92 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 (@Transfer.Prog.models_empty q81.stage) q85 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q40 _ (fun i => q84 i ⊕ q84 i) q90 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q84 q94 q85 :); have q96 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q95 :); have q98 := (@Transfer.Prog.fits q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.left)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q97 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q69 (q81.run i)⟩, q71 (q81.run i)⟩, q73 (q81.run i)⟩, q75 (q81.run i)⟩, q82 i⟩, q84 i⟩) q91 q96 :);
        (Transfer.doneBase q81.stage _ q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ q18 _ _ q80 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℝ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Nat.Primes) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) StationField) q108 :)
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q134 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q132 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q130 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q129 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7
        (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q27 :);
        have q127 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q121 : (∀ (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i))))), Rep q30.stage q29 q31 → Transfer.Tr q30.stage (∀ (x : NSA.Obj.El (vec q4 q29 q40)), Land.Holds q58 x → Land.Holds q65 (Rod.hit
                                                                                              (left z) x)) fun i => ∀ (y : Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))), Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) y → Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i)))
                                                                                              (Atlas.Rod.hit Atlas.left y)) := (fun (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5
        (q15.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q6 q15) q30) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run i))) q35 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run i))) q36 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) q33 _ q29 _ q31 q38 q32 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => q20 (q30.run i) ⊕ q20 (q30.run i)) q39 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ q20 q21 q30))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q41 :);
        let q44 := (vec q4 q29 q40 :); have q119 := (fun (q43 : NSA.Obj.El q44) (q45 : Reidx q30.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q45.run i)) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))))
        (q47 : Rep q45.stage q43 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run (q45.run i)))) q48 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q15) q30) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run (q45.run i)))) q49 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q8 q15) q30) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run (q45.run i)))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q45.run i))) q51 (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q30) q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q20 (q30.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _
        (fun i => q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))) q52 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q55
        (@Rep.reidx _ q33 _ q29 q31 q32 q45) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q40) _ q55 :); have q59 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q40) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q29) q58 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.earth (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run
        (q45.run i))))) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i)))) q56 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ q43 _ q46 q59 q47 :);
        have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q62 (Rep.reidx q32 q45) :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q22) _ q62 :); have q66 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.earth (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20 (q30.run
        (q45.run i)))) q63 q64 :); have q67 := (@Rod.hit._proof_1 qi1 q4 p q40 q22 q29 (left z) q43 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q55 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q113 := (@Transfer.Prog.models_push q45.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q97
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q22) (left z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩) (fun i => Atlas.left) q112 q111 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q113 (Rep.reidx q32 q45) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) q44 _ q43 _ q46 q114 q47 :); have q116 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec q4 q29 q22) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65) (Rod.hit (left z) q43) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7
        (q15.run (q30.run (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩, Atlas.earth (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20
        (q30.run (q45.run i)))⟩) (fun i => Atlas.Rod.hit Atlas.left (q46 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q115) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q116 :); (Transfer.tr_arrow
        (Land.Holds q58 q43) (Land.Holds q65 (Rod.hit (left z) q43)) _ _ q61 q117 :) :); (@Transfer.tr_all q30.stage q44 (fun i => Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))) (fun ⦃x⦄ => Land.Holds q58 x → Land.Holds q65
        (Rod.hit (left z) x)) (fun i ⦃x⦄ => Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) x → Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20
        (q30.run i))) (Atlas.Rod.hit Atlas.left x)) q42 q119 :) :); have q122 := (Transfer.tr_all q33 _ (fun ⦃c⦄ => ∀ ⦃x : NSA.Obj.El (vec q4 c q40)⦄, Land.Holds q58 x → Land.Holds q65 (Rod.hit (left z) x)) (fun i ⦃c⦄ =>
        ∀ ⦃x : Atlas.Chip.Vec c (q20 i ⊕ q20 i)⦄, Atlas.landHas (Atlas.earth (q16 i (q5 (q15.run i))) (q20 i ⊕ q20 i)) x → Atlas.landHas (Atlas.earth (q16 i (q5 (q15.run i))) (q20 i)) (Atlas.Rod.hit Atlas.left x)) q28 q121 :);
        have q125 := (fun (q123 : ShelfModel.Sample) => @q0 (q2 (q15.run q123)) (q5 (q15.run q123)) (q7 (q15.run q123)) (q9 (q15.run q123)) (q16 q123) (q20 q123) :); have q126 := (Transfer.finish (Rod.Sends (left z) q58 q65) _ q122 q125 :);
        (Transfer.doneBase q15.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ q18 _ _ q14 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q134 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q136 :)
      exact Transfer.doneClose _ _ q138); clear p left_earth; intro capture p capture capture capture capture); exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inl i))

def right : z.Rod p z.twin z.L := Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × Type) (fun ρ => Atlas.Rod ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) ((delta% ρ.2) ⊕ (delta% ρ.2)) (delta% ρ.2)) (fun ρ => Atlas.right) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z.toParams)
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z.toParams)) (delta% z.toSettings.12)) (rods z.toParams p (twin z.toParams) z.L) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       let q4 := z.toParams
                                       let q18 := atlases q4
                                       let q19 := maps q4
                                       let q22 := q4.L
                                       let q29 := twin q4
                                       have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                         (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q41 := (fun (q7 : ShelfModel.Sample → ℕ)
                                         (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q39 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) =>
                                         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :);
                                         have q38 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) =>
                                         have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15) :);
                                         have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25
                                         (@Rep.reidx q1 _ _ _ q9 q10 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q36 := (fun
                                         (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q20 q27 q21 :);
                                         have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q20 (@Transfer.Prog.models_empty q15.stage) q21 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                         ρ.2 ⊕ ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i => q20 i ⊕ q20 i) q27 q31 :); have q33 := (Transfer.Prog.models_push _
                                         (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20 q32 q21 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q33 :);
                                         have q35 := (@Transfer.Prog.fits q15.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                         Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.right) (Transfer.Prog.push
                                         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                         ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                                         ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                         ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22)
                                         (rods q4 p q29 q22) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run i)⟩, q5 (q15.run i)⟩, q7 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩, q20 i⟩) q28 q34 :); (Transfer.doneBase q15.stage _ q35 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q36 :) :); (Transfer.discharge _ _ q18 _ _ q14 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                         (@Transfer.tr_std q1 Type ℝ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q43 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q45 :)
                                       exact Transfer.doneClose _ _ q47))

@[simp] lemma right_zip (x y : z.yarn c) : z.right.hit
  (z.zip x y) = y := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {c : Atlas.Chip (capture_3 p)} (capture_4 : Type)
                           (x y : Atlas.Chip.Vec c capture_4), Atlas.Rod.hit Atlas.right (Atlas.zip x y) = y from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 _
                                                                                 let q4 := z.toParams
                                                                                 let q18 := atlases q4
                                                                                 let q19 := maps q4
                                                                                 let q29 := chip q4 p
                                                                                 let q32 := q4.L
                                                                                 let q44 := yarn q4 c
                                                                                 let q56 := twin q4
                                                                                 let q57 := zip q4 x y
                                                                                 have q58 := @Rod.hit._proof_1 qi1 q4 p q56 q32 c (right z) q57
                                                                                 let q100 := rods q4 p q56 q32
                                                                                 have q113 := fun (q71 : ShelfModel.Stage) => have q111 := (fun (q72 : ShelfModel.Sample → StationField) (q73 : Rep q71 q4.k q72) =>
                                                                                   have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q72 (@Transfer.Prog.models_empty q71) q73 :);
                                                                                   have q109 := (fun (q74 : ShelfModel.Sample → Nat.Primes) (q75 : Rep q71 p q74) => have q107 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q71 q4.n q76) =>
                                                                                   have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q76 q80 q77 :); have q105 := (fun (q78 : ShelfModel.Sample → ℝ)
                                                                                   (q79 : Rep q71 q4.bar q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q78 q81 q79 :);
                                                                                   have q83 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q82 :); have q104 := (fun (q84 : Reidx q71)
                                                                                   (q85 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q72 (q84.run i)) p (q76 (q84.run i)) (q78 (q84.run i))) (q86 : Rep q84.stage q19 q85) =>
                                                                                   have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q72 (q84.run i))
                                                                                   (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx q71 _ _ _ q72 q73 q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                   (fun i => q74 (q84.run i)) q89 (Rep.reidx q75 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q76
                                                                                   (q84.run i)) q90 (Rep.reidx q77 q84) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q78 (q84.run i)) q91
                                                                                   (@Rep.reidx q71 _ _ _ q78 q79 q84) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q85 q92 q86 :); have q102 := (fun (q87 : ShelfModel.Sample → Type)
                                                                                   (q88 : Rep q84.stage q32 q87) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q87 q93 q88 :);
                                                                                   have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q87 (@Transfer.Prog.models_empty q84.stage) q88 :);
                                                                                   have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ q56 _ (fun i => q87 i ⊕ q87 i) q93 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ q32 _ q87 q97 q88 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod
                                                                                   (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q98 :); have q101 := (@Transfer.Prog.fits q84.stage
                                                                                   ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                   Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.right) (Transfer.Prog.push
                                                                                   ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
                                                                                   (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                                   Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q32) q100
                                                                                   (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q72 (q84.run i)⟩, q74 (q84.run i)⟩, q76 (q84.run i)⟩, q78 (q84.run i)⟩, q85 i⟩, q87 i⟩) q94 q99 :);
                                                                                   (Transfer.doneBase q84.stage _ q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage (Type 1) Type) q102 :) :);
                                                                                   (Transfer.discharge _ _ q18 _ _ q83 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℝ) q105 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℕ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                   (@Transfer.tr_std q71 Type Nat.Primes) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 1) StationField) q111 :)
                                                                                 have q144 := fun (q1 : ShelfModel.Stage) => have q142 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) =>
                                                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q140 := (fun
                                                                                   (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q138 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) =>
                                                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q136 := (fun (q9 : ShelfModel.Sample → ℝ)
                                                                                   (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :);
                                                                                   have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q135 := (fun (q15 : Reidx q1)
                                                                                   (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) =>
                                                                                   have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i))
                                                                                   (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                                   (fun i => q5 (q15.run i)) q20 (Rep.reidx q6 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q21
                                                                                   (Rep.reidx q8 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q22
                                                                                   (@Rep.reidx q1 _ _ _ q9 q10 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                                   (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q134 := (fun (q26 : Reidx q15.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q26.run i) (q5 (q15.run
                                                                                   (q26.run i))))) (q28 : Rep q26.stage c q27) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2
                                                                                   (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q26) :);
                                                                                   have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q26.run i))) q33 (Rep.reidx (Rep.reidx q6 q15) q26) :);
                                                                                   have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q26.run i))) q34 (@Rep.reidx _ _ _ _ _
                                                                                   (Rep.reidx q8 q15) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q26.run i))) q35
                                                                                   (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q26) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q26.run i)) q36 (@Rep.reidx _ q18 _ q19 q16 q17 q26) :);
                                                                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q29 _ c _ q27 q37 q28 :); have q132 := (fun (q30 : ShelfModel.Sample → Type)
                                                                                   (q31 : Rep q26.stage q32 q30) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ q30 q38 q31 :);
                                                                                   have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q39 :); have q131 := (fun (q41 : Reidx q26.stage)
                                                                                   (q42 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q27 (q41.run i)) (q30 (q41.run i))) (q43 : Rep q41.stage x q42) => have q45 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q26.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
                                                                                   (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q26) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q26.run (q41.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q26) q41) :);
                                                                                   have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q26.run (q41.run i)))) q46 (@Rep.reidx _ _ _ _ _
                                                                                   (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q26) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run
                                                                                   (q26.run (q41.run i)))) q47 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q26) q41) :);
                                                                                   have q49 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q26.run (q41.run i))) q48
                                                                                   (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q26) q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                                   (ρ.2 ρ.1.1.1.2)) q29 _ c _ (fun i => q27 (q41.run i)) q49 (@Rep.reidx _ q29 _ c q27 q28 q41) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ q32 _ (fun i => q30 (q41.run i)) q50 (@Rep.reidx _ _ _ _ q30 q31 q41) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                   Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q51 :); have q130 := (fun (q53 : Reidx q41.stage) (q54 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q27 (q41.run (q53.run i)))
                                                                                   (q30 (q41.run (q53.run i)))) (q55 : Rep q53.stage y q54) => have q59 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
                                                                                   (@Rep.reidx q1 _ _ _ q2 q3 q15) q26) q41) q53 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2
                                                                                   (q15.run (q26.run (q41.run (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) q59 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                                   (Rep.reidx q6 q15) q26) q41) q53 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q26.run (q41.run
                                                                                   (q53.run i))))) q60 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q26.run (q41.run
                                                                                   (q53.run i))))) q62 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q26) q41) q53) :); have q64 := (Rep.reidx
                                                                                   (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q26) q41) q53 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                   (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q26.run (q41.run (q53.run i))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q26.run (q41.run (q53.run i)))) q65 (@Rep.reidx _ q18 _ q19 _
                                                                                   (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q26) q41) q53) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ q4.L _ (fun i => q30 (q41.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ _ _
                                                                                   (@Rep.reidx _ _ _ _ q30 q31 q41) q53) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Type) (GermKit.U.standard Type) _ q56 _ (fun i => q30 (q41.run (q53.run i)) ⊕ q30 (q41.run (q53.run i))) q66 q68 :);
                                                                                   have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ (fun i => q30 (q41.run (q53.run i))) q69 (@Rep.reidx _ _ _ _ _
                                                                                   (@Rep.reidx _ _ _ _ q30 q31 q41) q53) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _
                                                                                   (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q66 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q30 q31 q41) q53)) :);
                                                                                   have q115 := (@Transfer.Prog.models_push q53.stage
                                                                                   ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                   (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q100 (Transfer.Prog.push
                                                                                   ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                   ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
                                                                                   (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                                   Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q56) q32)
                                                                                   (right z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run (q41.run (q53.run i))))⟩, q5 (q15.run (q26.run (q41.run (q53.run i))))⟩, q7 (q15.run (q26.run
                                                                                   (q41.run (q53.run i))))⟩, q9 (q15.run (q26.run (q41.run (q53.run i))))⟩, q16 (q26.run (q41.run (q53.run i)))⟩, q30 (q41.run (q53.run i)) ⊕ q30 (q41.run
                                                                                   (q53.run i))⟩, q30 (q41.run (q53.run i))⟩) (fun i => Atlas.right) q70 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                                   (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 _ c _ (fun i => q27 (q41.run (q53.run i))) q115 (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c q27 q28 q41) q53) :);
                                                                                   have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q30 (q41.run (q53.run i))) q66 (@Rep.reidx _ _ _ _ _
                                                                                   (@Rep.reidx _ _ _ _ q30 q31 q41) q53) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q29 _ c _ (fun i => q27
                                                                                   (q41.run (q53.run i))) q117 (Rep.reidx (@Rep.reidx _ q29 _ c q27 q28 q41) q53) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                   Atlas.Chip.Vec ρ.2 ρ.1.2) q44 _ x _ (fun i => q42 (q53.run i)) q118 (@Rep.reidx _ q44 _ x q42 q43 q53) :); have q120 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ y _ q54 q119 q55 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@zip._proof_1 q4 qi1 p c x y) _ q120 :);
                                                                                   have q122 := (@Transfer.Prog.models_push q53.stage
                                                                                   ((ρ : (ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
                                                                                   (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec q4 c q56) (Transfer.Prog.push
                                                                                   ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
                                                                                   (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 (Transfer.Prog.push
                                                                                   ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                   (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q100 (Transfer.Prog.push
                                                                                   ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                   ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                   (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
                                                                                   (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                                   Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q56) q32)
                                                                                   (right z)) c) q57 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run (q41.run (q53.run i))))⟩, q5 (q15.run (q26.run (q41.run (q53.run i))))⟩, q7 (q15.run
                                                                                   (q26.run (q41.run (q53.run i))))⟩, q9 (q15.run (q26.run (q41.run (q53.run i))))⟩, q16 (q26.run (q41.run (q53.run i)))⟩, q30 (q41.run (q53.run i)) ⊕ q30
                                                                                   (q41.run (q53.run i))⟩, q30 (q41.run (q53.run i))⟩, Atlas.right⟩, q27 (q41.run (q53.run i))⟩) (fun i => Atlas.zip (q42 (q53.run i)) (q54 i)) q116 q121 :);
                                                                                   have q123 := (Transfer.tr_eq _ _ (Rod.hit (right z) q57) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q122) q55 :);
                                                                                   have q128 : (∀ (q124 : ShelfModel.Sample), Atlas.Rod.hit Atlas.right (Atlas.zip (q42 (q53.run q124)) (q54 q124)) = q54 q124) := (fun
                                                                                   (q124 : ShelfModel.Sample) => let q125 := (q41.run (q53.run q124) :); let q126 := (q15.run (q26.run q125) :); (@q0 (q2 q126) (q5 q126) (q7 q126) (q9 q126)
                                                                                   (q16 (q26.run q125)) (q27 q125) (q30 q125) (q42 (q53.run q124)) (q54 q124) :) :); (Transfer.doneBase q53.stage _ (Transfer.finish _ _ q123 q128) :) :);
                                                                                   (Transfer.discharge _ _ q44 _ _ q52 q130 :) :); (Transfer.discharge _ _ q44 _ _ q40 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                   (@Transfer.tr_std q26.stage (Type 1) Type) q132 :) :); (Transfer.discharge _ _ q29 _ _ q25 q134 :) :); (Transfer.discharge _ _ q18 _ _ q14 q135 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q138 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q140 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q142 :)
                                                                                 exact Transfer.doneClose _ _ q144); clear p c right_zip x y; intro capture p capture capture capture c capture x y); rfl

lemma right_sea : (z.right (p := p)).Sends z.sea z.sea := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) ⦃c : Atlas.Chip (capture_3 p)⦄ ⦃x : Atlas.Chip.Vec c
     (capture_4 ⊕ capture_4)⦄, Atlas.landHas (Atlas.sea (capture_3 p) (capture_4 ⊕ capture_4)) x → Atlas.landHas (Atlas.sea (capture_3 p) capture_4) (Atlas.Rod.hit Atlas.right x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.toParams
      let q18 := atlases q4
      let q19 := maps q4
      let q22 := q4.L
      let q33 := chip q4 p
      let q40 := twin q4
      let q58 : (Land q4 p q40) := sea q4
      let q65 : (Land q4 p q22) := sea q4
      let q97 := rods q4 p q40 q22
      have q110 := fun (q68 : ShelfModel.Stage) => have q108 := (fun (q69 : ShelfModel.Sample → StationField) (q70 : Rep q68 q4.k q69) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q106 := (fun (q71 : ShelfModel.Sample → Nat.Primes) (q72 : Rep q68 p q71) => have q104 := (fun (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q68 q4.n q73) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q73 q77 q74 :); have q102 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q68 q4.bar q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ q75 q78 q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q79 :); have q101 := (fun (q81 : Reidx q68)
        (q82 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q69 (q81.run i)) p (q73 (q81.run i)) (q75 (q81.run i))) (q83 : Rep q81.stage q19 q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q4.k _ (fun i => q69 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q68 _ _ _ q69 q70 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q71
        (q81.run i)) q86 (Rep.reidx q72 q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q73 (q81.run i)) q87 (Rep.reidx q74 q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q75 (q81.run i)) q88 (@Rep.reidx q68 _ _ _ q75 q76 q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q82 q89 q83 :);
        have q99 := (fun (q84 : ShelfModel.Sample → Type) (q85 : Rep q81.stage q22 q84) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 q90 q85 :); have q92 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 (@Transfer.Prog.models_empty q81.stage) q85 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q40 _ (fun i => q84 i ⊕ q84 i) q90 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q84 q94 q85 :); have q96 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q95 :); have q98 := (@Transfer.Prog.fits q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.right)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q97 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q69 (q81.run i)⟩, q71 (q81.run i)⟩, q73 (q81.run i)⟩, q75 (q81.run i)⟩, q82 i⟩, q84 i⟩) q91 q96 :);
        (Transfer.doneBase q81.stage _ q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ q18 _ _ q80 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℝ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Nat.Primes) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) StationField) q108 :)
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q134 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q132 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q130 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q129 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7
        (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q27 :);
        have q127 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q121 : (∀ (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i))))), Rep q30.stage q29 q31 → Transfer.Tr q30.stage (∀ (x : NSA.Obj.El (vec q4 q29 q40)), Land.Holds q58 x → Land.Holds q65 (Rod.hit
                                                                                              (right z) x)) fun i => ∀ (y : Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))), Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) y → Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i)))
                                                                                              (Atlas.Rod.hit Atlas.right y)) := (fun (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5
        (q15.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q6 q15) q30) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run i))) q35 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run i))) q36 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) q33 _ q29 _ q31 q38 q32 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => q20 (q30.run i) ⊕ q20 (q30.run i)) q39 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ q20 q21 q30))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q41 :);
        let q44 := (vec q4 q29 q40 :); have q119 := (fun (q43 : NSA.Obj.El q44) (q45 : Reidx q30.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q45.run i)) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))))
        (q47 : Rep q45.stage q43 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run (q45.run i)))) q48 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q15) q30) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run (q45.run i)))) q49 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q8 q15) q30) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run (q45.run i)))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q45.run i))) q51 (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q30) q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q20 (q30.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _
        (fun i => q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))) q52 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q55
        (@Rep.reidx _ q33 _ q29 q31 q32 q45) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 q4 p q40) _ q55 :); have q59 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q40) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q29) q58 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.sea (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run
        (q45.run i))))) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i)))) q56 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ q43 _ q46 q59 q47 :);
        have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q62 (Rep.reidx q32 q45) :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 q4 p q22) _ q62 :); have q66 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.sea (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20 (q30.run
        (q45.run i)))) q63 q64 :); have q67 := (@Rod.hit._proof_1 qi1 q4 p q40 q22 q29 (right z) q43 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q55 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q113 := (@Transfer.Prog.models_push q45.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q97
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q22) (right z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩) (fun i => Atlas.right) q112 q111 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q113 (Rep.reidx q32 q45) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) q44 _ q43 _ q46 q114 q47 :); have q116 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec q4 q29 q22) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65) (Rod.hit (right z) q43) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7
        (q15.run (q30.run (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩, Atlas.sea (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20
        (q30.run (q45.run i)))⟩) (fun i => Atlas.Rod.hit Atlas.right (q46 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q115) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q116 :); (Transfer.tr_arrow
        (Land.Holds q58 q43) (Land.Holds q65 (Rod.hit (right z) q43)) _ _ q61 q117 :) :); (@Transfer.tr_all q30.stage q44 (fun i => Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))) (fun ⦃x⦄ => Land.Holds q58 x → Land.Holds q65
        (Rod.hit (right z) x)) (fun i ⦃x⦄ => Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) x → Atlas.landHas (Atlas.sea (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20
        (q30.run i))) (Atlas.Rod.hit Atlas.right x)) q42 q119 :) :); have q122 := (Transfer.tr_all q33 _ (fun ⦃c⦄ => ∀ ⦃x : NSA.Obj.El (vec q4 c q40)⦄, Land.Holds q58 x → Land.Holds q65 (Rod.hit (right z) x)) (fun i ⦃c⦄ =>
        ∀ ⦃x : Atlas.Chip.Vec c (q20 i ⊕ q20 i)⦄, Atlas.landHas (Atlas.sea (q16 i (q5 (q15.run i))) (q20 i ⊕ q20 i)) x → Atlas.landHas (Atlas.sea (q16 i (q5 (q15.run i))) (q20 i)) (Atlas.Rod.hit Atlas.right x)) q28 q121 :);
        have q125 := (fun (q123 : ShelfModel.Sample) => @q0 (q2 (q15.run q123)) (q5 (q15.run q123)) (q7 (q15.run q123)) (q9 (q15.run q123)) (q16 q123) (q20 q123) :); have q126 := (Transfer.finish (Rod.Sends
        (right z) q58 q65) _ q122 q125 :); (Transfer.doneBase q15.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ q18 _ _ q14 q129 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q136 :)
      exact Transfer.doneClose _ _ q138); clear p right_sea; intro capture p capture capture capture capture); exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inr i))
lemma right_earth : (z.right (p := p)).Sends z.earth z.earth := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) ⦃c : Atlas.Chip (capture_3 p)⦄ ⦃x : Atlas.Chip.Vec c
     (capture_4 ⊕ capture_4)⦄, Atlas.landHas (Atlas.earth (capture_3 p) (capture_4 ⊕ capture_4)) x → Atlas.landHas (Atlas.earth (capture_3 p) capture_4) (Atlas.Rod.hit Atlas.right x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.toParams
      let q18 := atlases q4
      let q19 := maps q4
      let q22 := q4.L
      let q33 := chip q4 p
      let q40 := twin q4
      let q58 : (Land q4 p q40) := earth q4
      let q65 : (Land q4 p q22) := earth q4
      let q97 := rods q4 p q40 q22
      have q110 := fun (q68 : ShelfModel.Stage) => have q108 := (fun (q69 : ShelfModel.Sample → StationField) (q70 : Rep q68 q4.k q69) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q106 := (fun (q71 : ShelfModel.Sample → Nat.Primes) (q72 : Rep q68 p q71) => have q104 := (fun (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q68 q4.n q73) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q73 q77 q74 :); have q102 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q68 q4.bar q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ q75 q78 q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q79 :); have q101 := (fun (q81 : Reidx q68)
        (q82 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q69 (q81.run i)) p (q73 (q81.run i)) (q75 (q81.run i))) (q83 : Rep q81.stage q19 q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q4.k _ (fun i => q69 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q68 _ _ _ q69 q70 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q71
        (q81.run i)) q86 (Rep.reidx q72 q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q73 (q81.run i)) q87 (Rep.reidx q74 q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q75 (q81.run i)) q88 (@Rep.reidx q68 _ _ _ q75 q76 q81) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q82 q89 q83 :);
        have q99 := (fun (q84 : ShelfModel.Sample → Type) (q85 : Rep q81.stage q22 q84) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 q90 q85 :); have q92 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ q84 (@Transfer.Prog.models_empty q81.stage) q85 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q40 _ (fun i => q84 i ⊕ q84 i) q90 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q84 q94 q85 :); have q96 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q95 :); have q98 := (@Transfer.Prog.fits q81.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) (ρ.2 ⊕ ρ.2) ρ.2) (fun ρ => Atlas.right)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q97 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q69 (q81.run i)⟩, q71 (q81.run i)⟩, q73 (q81.run i)⟩, q75 (q81.run i)⟩, q82 i⟩, q84 i⟩) q91 q96 :);
        (Transfer.doneBase q81.stage _ q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ q18 _ _ q80 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℝ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Nat.Primes) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) StationField) q108 :)
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q134 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q132 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q130 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q129 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7
        (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q27 :);
        have q127 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q121 : (∀ (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q30.run i) (q5 (q15.run
                                                                                              (q30.run i))))), Rep q30.stage q29 q31 → Transfer.Tr q30.stage (∀ (x : NSA.Obj.El (vec q4 q29 q40)), Land.Holds q58 x → Land.Holds q65 (Rod.hit
                                                                                              (right z) x)) fun i => ∀ (y : Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))), Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5
                                                                                              (q15.run (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) y → Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20
                                                                                              (q30.run i))) (Atlas.Rod.hit Atlas.right y)) := (fun (q29 : Cell q4 p) (q30 : Reidx q15.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q16
        (q30.run i) (q5 (q15.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run i))) q34 (Rep.reidx
        (Rep.reidx q6 q15) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run i))) q35 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q30) :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run i))) q36 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) q33 _ q29 _ q31 q38 q32 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _ (fun i => q20 (q30.run i) ⊕ q20 (q30.run i)) q39 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ q20 q21 q30))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q41 :);
        let q44 := (vec q4 q29 q40 :); have q119 := (fun (q43 : NSA.Obj.El q44) (q45 : Reidx q30.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q31 (q45.run i)) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))))
        (q47 : Rep q45.stage q43 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q30.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q30) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q30.run (q45.run i)))) q48 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q15) q30) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q30.run (q45.run i)))) q49 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q8 q15) q30) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q30.run (q45.run i)))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q9 q10 q15) q30) q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q30.run (q45.run i))) q51 (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q30) q45) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q20 (q30.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q40 _
        (fun i => q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))) q52 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q55
        (@Rep.reidx _ q33 _ q29 q31 q32 q45) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q40) _ q55 :); have q59 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q40) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q29) q58 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.earth (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run
        (q45.run i))))) (q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i)))) q56 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ q43 _ q46 q59 q47 :);
        have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q62 (Rep.reidx q32 q45) :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q22) _ q62 :); have q66 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩) (fun i => Atlas.earth (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20 (q30.run
        (q45.run i)))) q63 q64 :); have q67 := (@Rod.hit._proof_1 qi1 q4 p q40 q22 q29 (right z) q43 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q30) q45)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q45.run i))) q55 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q20 q21 q30) q45) :); have q113 := (@Transfer.Prog.models_push q45.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q97
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q40) q22) (right z) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7 (q15.run (q30.run
        (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i)) ⊕ q20 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩) (fun i => Atlas.right) q112 q111 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q33 _ q29 _ (fun i => q31 (q45.run i)) q113 (Rep.reidx q32 q45) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) q44 _ q43 _ q46 q114 q47 :); have q116 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec q4 q29 q22) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q22) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) q29) q65) (Rod.hit (right z) q43) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q30.run (q45.run i)))⟩, q5 (q15.run (q30.run (q45.run i)))⟩, q7
        (q15.run (q30.run (q45.run i)))⟩, q9 (q15.run (q30.run (q45.run i)))⟩, q16 (q30.run (q45.run i))⟩, q20 (q30.run (q45.run i))⟩, q31 (q45.run i)⟩, Atlas.earth (q16 (q30.run (q45.run i)) (q5 (q15.run (q30.run (q45.run i))))) (q20
        (q30.run (q45.run i)))⟩) (fun i => Atlas.Rod.hit Atlas.right (q46 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q115) :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q116 :); (Transfer.tr_arrow
        (Land.Holds q58 q43) (Land.Holds q65 (Rod.hit (right z) q43)) _ _ q61 q117 :) :); (@Transfer.tr_all q30.stage q44 (fun i => Atlas.Chip.Vec (q31 i) (q20 (q30.run i) ⊕ q20 (q30.run i))) (fun ⦃x⦄ => Land.Holds q58 x → Land.Holds q65
        (Rod.hit (right z) x)) (fun i ⦃x⦄ => Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20 (q30.run i) ⊕ q20 (q30.run i))) x → Atlas.landHas (Atlas.earth (q16 (q30.run i) (q5 (q15.run (q30.run i)))) (q20
        (q30.run i))) (Atlas.Rod.hit Atlas.right x)) q42 q119 :) :); have q122 := (Transfer.tr_all q33 _ (fun ⦃c⦄ => ∀ ⦃x : NSA.Obj.El (vec q4 c q40)⦄, Land.Holds q58 x → Land.Holds q65 (Rod.hit (right z) x)) (fun i ⦃c⦄ =>
        ∀ ⦃x : Atlas.Chip.Vec c (q20 i ⊕ q20 i)⦄, Atlas.landHas (Atlas.earth (q16 i (q5 (q15.run i))) (q20 i ⊕ q20 i)) x → Atlas.landHas (Atlas.earth (q16 i (q5 (q15.run i))) (q20 i)) (Atlas.Rod.hit Atlas.right x)) q28 q121 :);
        have q125 := (fun (q123 : ShelfModel.Sample) => @q0 (q2 (q15.run q123)) (q5 (q15.run q123)) (q7 (q15.run q123)) (q9 (q15.run q123)) (q16 q123) (q20 q123) :); have q126 := (Transfer.finish (Rod.Sends
        (right z) q58 q65) _ q122 q125 :); (Transfer.doneBase q15.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ q18 _ _ q14 q129 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q136 :)
      exact Transfer.doneClose _ _ q138); clear p right_earth; intro capture p capture capture capture capture); exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inr i))

lemma zip_earth {x y : z.yarn c} (h : x ∈ₗ z.earth) (k : y ∈ₗ z.earth) :
    z.zip x y ∈ₗ z.earth := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
     (capture_4 : Type) {c : Atlas.Chip (capture_3 p)} {x : Atlas.Chip.Vec c capture_4}, Atlas.landHas (Atlas.earth (capture_3 p) capture_4) x → ∀ {y : Atlas.Chip.Vec c capture_4}, Atlas.landHas (Atlas.earth
     (capture_3 p) capture_4) y → Atlas.landHas (Atlas.earth (capture_3 p) (capture_4 ⊕ capture_4)) (Atlas.zip x y) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := z.toParams
      let q18 := atlases q4
      let q19 := maps q4
      let q22 := q4.L
      let q32 := chip q4 p
      let q44 := yarn q4 c
      let q53 := parcel q4 p q22
      let q54 : (Land q4 p q22) := earth q4
      let q56 := vec q4 c q22
      let q96 := twin q4
      let q101 : (Land q4 p q96) := earth q4
      let q109 := zip q4 x y
      have q132 := fun (q1 : ShelfModel.Stage) => have q130 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q128 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q126 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q124 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q123 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7
        (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q27 :);
        have q121 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) => have q120 := (fun (q29 : Reidx q15.stage) (q30 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q29.run i) (q5 (q15.run (q29.run i)))))
        (q31 : Rep q29.stage c q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q15) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q29.run i))) q33 (Rep.reidx (Rep.reidx q6 q15) q29) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q29.run i))) q34 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q29.run i))) q35 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q29.run i)) q36 (@Rep.reidx _ q18 _ q19 q16 q17 q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) q32 _ c _ q30 q37 q31 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q29.run i)) q38 (@Rep.reidx _ _ _ _ q20 q21 q29) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q39 :); have q119 := (fun (q41 : Reidx q29.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q30 (q41.run i)) (q20 (q29.run (q41.run i))))
        (q43 : Rep q41.stage x q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q29.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q29) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q29.run (q41.run i)))) q45 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q15) q29) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q29.run (q41.run i)))) q46 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q8 q15) q29) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q29.run (q41.run i)))) q47 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q9 q10 q15) q29) q41) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q29.run (q41.run i))) q48 (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q29) q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q29.run (q41.run i))) q49 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q20 q21 q29) q41) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q32 _ c _ (fun i => q30 (q41.run i)) q50 (@Rep.reidx _ q32 _ c q30 q31 q41) :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q22) _ q50 :); have q55 := (@Transfer.Prog.models_push q41.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q53 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) c) q54 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q29.run
        (q41.run i)))⟩, q5 (q15.run (q29.run (q41.run i)))⟩, q7 (q15.run (q29.run (q41.run i)))⟩, q9 (q15.run (q29.run (q41.run i)))⟩, q16 (q29.run (q41.run i))⟩, q20 (q29.run (q41.run i))⟩, q30 (q41.run i)⟩) (fun i => Atlas.earth (q16
        (q29.run (q41.run i)) (q5 (q15.run (q29.run (q41.run i))))) (q20 (q29.run (q41.run i)))) q51 q52 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q56 _ x _ q42 q55 q43 :);
        have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q57 :); have q118 := (fun (q59 : Reidx q41.stage) (q60 : ∀ (i : ShelfModel.Sample), Atlas.landHas (Atlas.earth (q16 (q29.run (q41.run (q59.run i))) (q5
        (q15.run (q29.run (q41.run (q59.run i)))))) (q20 (q29.run (q41.run (q59.run i))))) (q42 (q59.run i))) => have q61 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q29) q41) q59 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q29.run (q41.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q61 :); have q63 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q15) q29) q41) q59 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q29.run (q41.run (q59.run i))))) q62 q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q29.run (q41.run (q59.run i))))) q64 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q8 q15) q29) q41) q59) :); have q66 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q29) q41) q59 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _
        (fun i => q9 (q15.run (q29.run (q41.run (q59.run i))))) q65 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q29.run (q41.run (q59.run i)))) q67
        (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q29) q41) q59) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q32 _ c _ (fun i => q30 (q41.run (q59.run i))) q68
        (@Rep.reidx _ q32 _ c _ (@Rep.reidx _ q32 _ c q30 q31 q41) q59) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q29.run (q41.run (q59.run i)))) q69 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q29) q41) q59) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q70 :); have q117 := (fun (q72 : Reidx q59.stage)
        (q73 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q30 (q41.run (q59.run (q72.run i)))) (q20 (q29.run (q41.run (q59.run (q72.run i)))))) (q74 : Rep q72.stage y q73) => have q75 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q29) q41) q59) q72 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q29.run (q41.run (q59.run (q72.run i))))))
        (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ _ _ _ _ q61 q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))) q76
        (Rep.reidx q63 q72) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))) q77 q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))) q78 (@Rep.reidx _ _ _ _ _ q66 q72) :); have q80 := (Rep.reidx (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _
        (@Rep.reidx _ q18 _ q19 q16 q17 q29) q41) q59) q72 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q29.run (q41.run (q59.run
        (q72.run i))))) q79 q80 :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q29) q41) q59) q72 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q29.run (q41.run (q59.run (q72.run i))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q32 _ c _ (fun i => q30 (q41.run (q59.run
        (q72.run i)))) q83 (@Rep.reidx _ q32 _ c _ (@Rep.reidx _ q32 _ c _ (@Rep.reidx _ q32 _ c q30 q31 q41) q59) q72) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q22) _ q83 :);
        have q86 := (@Transfer.Prog.models_push q72.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q53 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
        Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q22) c) q54 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q29.run (q41.run (q59.run
        (q72.run i)))))⟩, q5 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))⟩, q7 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))⟩, q9 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))⟩, q16 (q29.run (q41.run (q59.run
        (q72.run i))))⟩, q20 (q29.run (q41.run (q59.run (q72.run i))))⟩, q30 (q41.run (q59.run (q72.run i)))⟩) (fun i => Atlas.earth (q16 (q29.run (q41.run (q59.run (q72.run i)))) (q5 (q15.run (q29.run (q41.run (q59.run (q72.run i)))))))
        (q20 (q29.run (q41.run (q59.run (q72.run i)))))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q56 _ y _ q73 q86 q74 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Atlas.landHas ρ.1.2 ρ.2) _ _ q87 :); have q116 := (fun (q89 : Reidx q72.stage) (q90 : ∀ (i : ShelfModel.Sample), Atlas.landHas (Atlas.earth (q16 (q29.run (q41.run (q59.run (q72.run (q89.run i))))) (q5 (q15.run (q29.run (q41.run
        (q59.run (q72.run (q89.run i)))))))) (q20 (q29.run (q41.run (q59.run (q72.run (q89.run i))))))) (q73 (q89.run i))) => have q91 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2
        (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))) (@Transfer.Prog.models_empty q89.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q61 q72) q89) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))) q91 (Rep.reidx (Rep.reidx q63 q72) q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7
        (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))) q92 (@Rep.reidx _ _ _ _ _ q75 q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q29.run (q41.run (q59.run
        (q72.run (q89.run i))))))) q93 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q66 q72) q89) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q29.run
        (q41.run (q59.run (q72.run (q89.run i)))))) q94 (@Rep.reidx _ q18 _ q19 _ q80 q89) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q96 _ (fun i => q20 (q29.run (q41.run (q59.run (q72.run
        (q89.run i))))) ⊕ q20 (q29.run (q41.run (q59.run (q72.run (q89.run i)))))) q95 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q89.stage)
        (@Rep.reidx _ _ _ _ _ q82 q89))) :); have q98 := (Rep.reidx (@Rep.reidx _ q32 _ c _ (@Rep.reidx _ q32 _ c _ (@Rep.reidx _ q32 _ c q30 q31 q41) q59) q72) q89 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) q32 _ c _ (fun i => q30 (q41.run (q59.run (q72.run (q89.run i))))) q97 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 q4 p q96) _ q97 :);
        have q102 := (@Transfer.Prog.models_push q89.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel q4 p q96) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q96) c) q101 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q29.run (q41.run
        (q59.run (q72.run (q89.run i))))))⟩, q5 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))⟩, q7 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))⟩, q9 (q15.run (q29.run (q41.run (q59.run (q72.run
        (q89.run i))))))⟩, q16 (q29.run (q41.run (q59.run (q72.run (q89.run i)))))⟩, q20 (q29.run (q41.run (q59.run (q72.run (q89.run i))))) ⊕ q20 (q29.run (q41.run (q59.run (q72.run (q89.run i)))))⟩, q30 (q41.run (q59.run (q72.run
        (q89.run i))))⟩) (fun i => Atlas.earth (q16 (q29.run (q41.run (q59.run (q72.run (q89.run i))))) (q5 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i)))))))) (q20 (q29.run (q41.run (q59.run (q72.run (q89.run i))))) ⊕ q20
        (q29.run (q41.run (q59.run (q72.run (q89.run i))))))) q99 q100 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.L _ (fun i => q20 (q29.run (q41.run (q59.run (q72.run (q89.run i)))))) q95
        (@Rep.reidx _ _ _ _ _ q82 q89) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q32 _ c _ (fun i => q30 (q41.run (q59.run (q72.run (q89.run i))))) q103 q98 :); have q105 := (Rep.reidx
        (@Rep.reidx _ q44 _ x _ (@Rep.reidx _ q44 _ x q42 q43 q59) q72) q89 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q44 _ x _ (fun i => q42 (q59.run (q72.run (q89.run i)))) q104 q105 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q44 _ y _ (fun i => q73 (q89.run i)) q106 (@Rep.reidx _ q44 _ y q73 q74 q89) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
        (@zip._proof_1 q4 qi1 p c x y) _ q107 :); have q110 := (@Transfer.Prog.models_push q89.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec q4 c q96) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel q4 p q96) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q32
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty q4.k) p) q4.n) q4.bar) q19) q96) c) q101) q109 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))⟩, q5 (q15.run (q29.run (q41.run
        (q59.run (q72.run (q89.run i))))))⟩, q7 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))⟩, q9 (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i))))))⟩, q16 (q29.run (q41.run (q59.run (q72.run (q89.run i)))))⟩, q20
        (q29.run (q41.run (q59.run (q72.run (q89.run i))))) ⊕ q20 (q29.run (q41.run (q59.run (q72.run (q89.run i)))))⟩, q30 (q41.run (q59.run (q72.run (q89.run i))))⟩, Atlas.earth (q16 (q29.run (q41.run (q59.run (q72.run (q89.run i))))) (q5
        (q15.run (q29.run (q41.run (q59.run (q72.run (q89.run i)))))))) (q20 (q29.run (q41.run (q59.run (q72.run (q89.run i))))) ⊕ q20 (q29.run (q41.run (q59.run (q72.run (q89.run i))))))⟩) (fun i => Atlas.zip (q42 (q59.run (q72.run
        (q89.run i)))) (q73 (q89.run i))) q102 q108 :); have q111 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q110 :); have q114 := (fun (q112 : ShelfModel.Sample) => q0 _ _ _ _ _ (q60 (q72.run (q89.run q112)))
        (q90 q112) :); have q115 := (Transfer.finish (Land.Holds q101 q109) _ q111 q114 :); (Transfer.doneBase q89.stage _ q115 :) :); (Transfer.dischargeProof _ _ _ k _ q88 q116 :) :); (Transfer.discharge _ _ q44 _ _ q71 q117 :) :);
        (Transfer.dischargeProof _ _ _ h _ q58 q118 :) :); (Transfer.discharge _ _ q44 _ _ q40 q119 :) :); (Transfer.discharge _ _ q32 _ _ q28 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage
        (Type 1) Type) q121 :) :); (Transfer.discharge _ _ q18 _ _ q14 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q130 :)
      exact Transfer.doneClose _ _ q132); clear p c zip_earth x y h k; intro capture p capture capture capture capture c x h y k)
  rw [Atlas.landHas,Atlas.earth,mem_lanes]
  rintro (i|j)
  · exact mem_lanes.mp h i
  · exact mem_lanes.mp k j

variable {X : z.ground p}

open Filter

lemma proj_ker (hp : z.Has p) (low : z.sea ≤ X) :
    (z.hotPair X).ker (Knobs.fst ..) ≤ z.hotPair (z.left.pull z.sea ⊓ X) := by
  intro o u hu
  obtain ⟨h,e⟩ := Zone.mem_ker.mp hu
  obtain ⟨m,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ h)
  rw [← Pin.eta (z := u)] at h ⊢
  rw [z.pair_color_iff hp low m n] at h
  rw [z.pair_color_iff hp (le_inf z.left_sea.pull low) m n]
  filter_upwards [h,z.color_zero (o := o) hp] with ω hx zero
  simp [hx]
  rwa [show u.fst = 0 from e]

lemma project (hp : z.Has p) (low : z.sea ≤ X)
    {L : z.soil p} (l : z.sea ≤ L)
    (full : z.left.send (X ⊓ z.earth) = L ⊓ z.earth) :
    (z.hotPair X).image (Knobs.fst ..) = z.hot L := by
  apply Zone.eq_of_le_of_dim_ge
  · intro o x hx
    obtain ⟨u,h,rfl⟩ := Zone.mem_image.mp hx
    obtain ⟨m,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ h)
    rw [act_fst,z.color_iff hp l m]
    rw [← Pin.eta (z := u),z.pair_color_iff hp low m n] at h
    filter_upwards [h] with ω h
    have t := z.left.into _ (Land.holds_inf.mpr
      ⟨h,z.zip_earth (z.color_earth ..) (z.color_earth ..)⟩)
    rw [full,left_zip,Land.holds_inf] at t; exact t.1
  · have h := le_inf low Land.sea_earth
    have k := (z.proj_ker hp low)
    have d := z.dim_hotPair hp (le_inf z.left_sea.pull low)
    rw [inf_assoc] at d
    have t := z.dim_hotPair hp low
    rw [← z.vol_add (link_ground le_rfl h (inf_le_right.trans le_sup_right))
      (le_inf z.left_sea.pull h) inf_le_right, z.vol_inf,z.left.vol,full] at t
    have e := congrArg (· / z.unit) (Zone.dim_ker_add_image (z.hotPair X) (Knobs.fst ..))
    rw [add_div] at e
    have b := (div_le_div_iff_of_pos_right z.unit_pos).mpr (Zone.dim_mono k)
    apply (div_le_div_iff_of_pos_right z.unit_pos).mp
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := z.toChassis
     let q3 := q2.toParams
     let q4 := q3.toSettings
     let q5 := Chassis.unit q2
     let q6 := Zone.dim (hot z L) / q5
     let q7 := Zone.dim (Zone.image (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))
     let q8 := q7 / q5
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Op.sub q11 (Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) (Scale.R.val q7 / Scale.R.val q5)
     let q13 : (Land q3 p q4.L) := sea q3
     let q14 : (Land q3 p q4.L) := earth q3
     let q15 := Tropic.Step.one q11
     let q16 := Rod.pull (left z) q13
     let q17 := vol q3 (sea q3) (q16 ⊓ (X ⊓ earth q3))
     let q18 := Scale.R.val q8
     have q19 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 2 q12 31 rfl rfl
     have q20 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 3 (Scale.R.val q7 / Scale.R.val q5) 31 rfl rfl
     have q21 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 4 (Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) 31 rfl rfl
     have q22 := Tropic.Op.subRow q11 (Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) (Scale.R.val q7 / Scale.R.val q5)
     have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22)
     have q24 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 5 q17 31 rfl rfl
     have q25 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 6 (vol q3 q13 (L ⊓ q14)) 31 rfl rfl
     have q26 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 7 (q17 + vol q3 q13 (L ⊓ q14)) 31 rfl rfl
     have q27 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 (@Eq.refl (Hy ℝ) (q17 + vol q3 q13 (L ⊓ q14)))
     have q28 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q27)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 8 _ 31 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q11 _ 9 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _
       (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 10 _ 31 rfl rfl) q17 _ q24 _ _ (@Tropic.spot_intro q11 _ 11 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ q17))
     have q30 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 14 (Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) 31 rfl rfl
     have q31 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 9 (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) 31 rfl rfl
     have q32 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 13 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) 31 rfl rfl
     have q33 := Tropic.Op.subRow q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)
     have q34 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33)
     have q35 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 15 (Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)) 31 rfl rfl
     have q36 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 11 (Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X))) / Scale.R.val q5) 31 rfl rfl
     have q37 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 12 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) 31 rfl rfl
     have q38 := Tropic.Op.subRow q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X))) / Scale.R.val q5)
     have q39 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38)
     have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 _ _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 0 _ 31 rfl rfl) _ _ q25 _ _ q21 (@Tropic.Op.subRow q11 _ _)) _ (@Tropic.Lin.radd q11 _ _ _
       (@Tropic.spot_intro q11 _ 12 _ 31 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q11 _ 13 _ 31 rfl rfl) rfl)) _ q39
     have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29) _ q40
     let q44 := Scale.R.val q6
     let q47 := Tropic.Step.two q11
     let q50 := Scale.v q4.G
     have q58 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
     let q59 := q4.bar
     have q60 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q4.u) q59 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q4)))
     have q61 := Tropic.Step.cmp_link q11 (Scale.v q4.r) q59 q15 (And.left q58) (Tropic.Step.cmp_z _ _ _ _ q60)
     have q64 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 8 (Scale.R.val (Zone.dim (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) 31 rfl rfl
     have q65 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 1 q15 31 rfl rfl
     have q66 := @Iff.mp _ (¬Tropic.Cmp q11 q50 q15 (Scale.R.val (Zone.dim (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14)))) (@Iff.refl _) t
     have q67 := Tropic.checked q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                         (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6 (fun h =>
                                         vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim (hotPair z X) / q5) - (q17 + vol q3 q13
       (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim (Zone.ker
       (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Scale.R.val
       (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
     have q73 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 10 (Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) 31 rfl rfl
     have q76 := @Iff.mp (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5 + q8) = Scale.R.val (Zone.dim (hotPair z X) / q5)) (Tropic.Good q11 false false (Tropic.Op.sub q11 (Scale.R.val
       (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5))) (@Tropic.Op.eqSub q11 _ _) (@Iff.mp _ _ (@RTrop.eq _ _ _) e)
     have q77 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q30 (Tropic.Step.of_zero _ _ false q76)
     have q78 := @Iff.mp (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) ≤ Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5)) (Tropic.Good q11 true true (Tropic.Op.sub q11 (Scale.R.val
       (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X))) / Scale.R.val q5))) (@Tropic.Op.leSub q11 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) b)
     have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q35 q78)
     have q80 := Tropic.spot_intro q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                            (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6
                                            (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim
       (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18)
       (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) 0 (Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) 31 rfl rfl
     have q88 := @Iff.mp _ (¬Tropic.Cmp q11 q50 q15 (Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14))) (@Iff.refl _) (@dim_hot qi1 _ qi2 _ hp _ l)
     have q90 := Tropic.checked q11 ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2
                                         (fun h => q12) fun h => Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6 (fun h =>
                                         vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13 (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim (hotPair z X) / q5) - (q17 + vol q3 q13
       (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5) (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim (Zone.ker
       (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Scale.R.val
       (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z
       (q16 ⊓ X))) / Scale.R.val q5)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
     have q92 := fun (q1 : ¬q6 ≤ q8) => have q46 := (fun (q43 : Tropic.Good q11 false false q12) => have q45 := (@Iff.mpr (q44 ≤ q18) (Tropic.Good q11 true true q12) (@Tropic.Op.leSub q11 _ _) (Tropic.Step.of_zero _ _ true q43) :); (q1
       (Iff.mpr (@RTrop.le q4.G q6 q8) q45) :) :); have q54 := (fun (q51 : q44 = q18) => have q52 := (@Iff.mp (q44 = q18) (Tropic.Good q11 false false q12) (@Tropic.Op.eqSub q11 _ _) q51 :); have q53 := (@Iff.mpr (q44 ≤ q18)
       (Tropic.Good q11 true true q12) (@Tropic.Op.leSub q11 _ _) (Tropic.Step.of_zero _ _ true q52) :); (q1 (Iff.mpr (@RTrop.le q4.G q6 q8) q53) :) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.R.gap _ q6 q8) (Iff.mpr
       (@Iff.refl _) q54) :); have q57 := (fun (q49 : ¬Tropic.Cmp q11 q50 q15 q12) => @Iff.mp _ (¬¬Grow q50 1 (q44 - q18)) (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q49) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q11 _ 1 q15 31 rfl rfl) _ _ q19 (Classical.byContradiction q57) q61 (Tropic.Mag.rootMark q11 q50) :); have q69 := (fun (q42 : Tropic.Promo q11 false q12 (Scale.R.val (Zone.dim
       (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14)))) => have q48 := (Tropic.Step.cmp_link _ q47 _ _ (@Tropic.Step.promo_cmp q11 q12 _ _ q42) q46 :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _
       (@Tropic.Mag.weak q11 _ q50 q47 q12 _ q19 _ _ (@Tropic.spot_intro q11 _ 8 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q11 q12 _ _ q42) q46 (@Tropic.Mag.twoMark q11 q50)) :);
       have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ q65 q66 q48 _ q63 q67 :); (Tropic.Mag.finish _ _ q68 :) :); have q72 := (fun (q70 : Tropic.Promo q11 true q12 (Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17)) =>
       have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 10 _ 31 rfl rfl) _ _ q65 (@Iff.mp _ _ (@Iff.refl _) d) (@Tropic.Step.cmp_link q11 q47 q12 _ (@Tropic.Step.promo_cmp q11 q12 _ _ q70) q46) _
       (@Tropic.Mag.plus q11 _ q50 _ q62 _ (@Tropic.Mag.weak q11 _ q50 q47 q12 _ q19 _ _ (@Tropic.spot_intro q11 _ 10 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q11 q12 _ _ q70) q46 (@Tropic.Mag.twoMark q11 q50)))
       (@Tropic.checked q11 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q64 q69) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q73 q72) :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q41) _ q74 :); have q84 := (fun (q82 : Tropic.Good q11 true true q12) => q1 (@Iff.mpr _ _
       (@RTrop.le q4.G q6 q8) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 _ _) q82)) :); have q86 := (fun (q9 : ¬Tropic.Promo q11 true q12 (Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14))) => have q81 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q80 q9) _ q79 :); (Tropic.Lin.finish q11
       ({ base := 31, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => Scale.R.val (Zone.dim (hot z L) / q5) - vol q3 q13 (L ⊓ q14)) fun h => q15) (Tropic.fork q11 2 (fun h => q12) fun h =>
            Scale.R.val q7 / Scale.R.val q5)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Scale.R.val (Zone.dim (hot z L)) / Scale.R.val q5) fun h => q17) (Tropic.fork q11 6 (fun h => vol q3 q13 (L ⊓ q14)) fun h => q17 + vol q3 q13
            (L ⊓ q14)))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Scale.R.val (Zone.dim (hotPair z X) / q5) - (q17 + vol q3 q13 (L ⊓ q14))) fun h => Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)
       (Tropic.fork q11 10 (fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X)) / q5) - q17) fun h => Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X))) / Scale.R.val q5)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) fun h => Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Tropic.fork q11 14 (fun h =>
       Tropic.Op.sub q11 (Scale.R.val (Zone.dim (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2))) / q5) + q18) (Scale.R.val (Zone.dim (hotPair z X)) / Scale.R.val q5)) fun h => Tropic.Op.sub q11 (Scale.R.val (Zone.dim
       (Zone.ker (hotPair z X) (Knobs.fst (Chassis.w q2) (Chassis.w q2)))) / Scale.R.val q5) (Scale.R.val (Zone.dim (hotPair z (q16 ⊓ X))) / Scale.R.val q5)))) }) true q12 true (Tropic.Pack.spot (Nat.pow 31 2))
       (@Tropic.spot_intro q11 _ 2 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
       (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot
       (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q81) 0 (@Tropic.checked q11 _ _ 31 rfl rfl) q84 :) :); have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :);
       have q89 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.weak q11 _ q50 q47 q12 _ q19 _ _ q80 q87 q46 (@Tropic.Mag.twoMark q11 q50)) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ q80 _ _ q65 q88
       (Tropic.Step.cmp_link _ q47 _ _ q87 q46) _ q89 q90 :); (Tropic.Mag.finish _ _ q91 :)
     exact Classical.byContradiction q92)

end Boat
end OAI.NumberTheory.RankCircuits.Square
