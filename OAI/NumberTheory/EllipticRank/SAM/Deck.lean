-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Balance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}
variable {I J K : Obj.{0}} {n : ℕˢ}

/-- Random history. `cap` keeps prefix, `refresh` for averaging
over fresh randomness at a slot. -/
abbrev Deck (n : ℕˢ) (J : Obj.{0}) := HFin n ⟶ᵢ J

namespace Deck
open Classical

def write (x : Deck n J) (t : ℕˢ) (j : J) : Deck n J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (delta% (delta% ρ.1).2)) × (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ i => if i.val = (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2) else (delta% ρ.2) i) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (delta% (delta% ρ.1).2)) (fun ρ => Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (Deck n J) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => (delta% (delta% ρ.1).2)) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) j) x) (Deck n J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q33 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q32 := (fun (q6 : Reidx q1)
         (q7 : (i : ShelfModel.Sample) → q4 (q6.run i)) (q8 : Rep q6.stage j q7) => have q30 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q6.stage n q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q9
         (@Transfer.Prog.models_empty q6.stage) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin
         (q9 i)) (@Transfer.Prog.models_empty q6.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q6.run i)) q13 (Rep.reidx q5 q6) :);
         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q6.stage) (q17 : (i : ShelfModel.Sample) → Fin (q9 (q16.run i)) → q4 (q6.run (q16.run i))) (q18 : Rep q16.stage x q17) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q9 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q10 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ (fun i => q4 (q6.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q5 q6) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q6.run (q16.run i))) q20 (Rep.reidx
         (Rep.reidx q3 q6) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q7 (q16.run i)) q21 (Rep.reidx q8 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2)
         (Deck n J) _ x _ q17 q22 q18 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q9
         (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q6.run (q16.run i))) q25 (Rep.reidx (Rep.reidx q5 q6) q16) :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ =>
         Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck n J) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) j) x) (Deck n J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q9 (q16.run i)⟩, q4 (q6.run (q16.run i))⟩, q2 (q6.run (q16.run i))⟩, q7 (q16.run i)⟩, q17 i⟩) q23 q27 :);
         (Transfer.doneBase q16.stage _ q28 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q15 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℕ) q30 :) :); (Transfer.discharge _ _ _ _ _ q5 q32 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
       exact Transfer.doneClose _ _ q37))
def cap (j₀ : J) (x : Deck n J) (t : ℕˢ) : Deck n J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Fin
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ i => if i.val < (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2) i else (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
    (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Deck n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j₀) (Deck n J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q33 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _
         (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q31 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 J q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q30 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q4 (q13.run i)) → q6 (q13.run i))
         (q15 : Rep q13.stage x q14) => have q28 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q6 (q13.run (q16.run i))) (q18 : Rep q16.stage j₀ q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ (fun i => q4 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q13) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i =>
         q6 (q13.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q7 q13) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q13.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q3 q13) q16) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Deck n J) _ x _ (fun i => q14 (q16.run i)) q21 (Rep.reidx q15 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q17 q22 q18 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q13.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q19) :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q6 (q13.run (q16.run i))) q24 (Rep.reidx (Rep.reidx q7 q13) q16) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
         if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
         (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Deck n J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j₀) (Deck n J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q4 (q13.run (q16.run i))⟩, q6 (q13.run (q16.run i))⟩, q2 (q13.run (q16.run i))⟩, q14
         (q16.run i)⟩, q17 i⟩) q23 q26 :); (Transfer.doneBase q16.stage _ q27 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q7 q13) q28 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q12 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) Type) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
       exact Transfer.doneClose _ _ q37))
def get (j₀ : J) (x : Deck n J) (t : ℕˢ) : J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2))) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun ρ => if h : (delta% (delta% (delta% (delta% ρ.1).1).1).2) < (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2)
    ⟨(delta% (delta% (delta% (delta% ρ.1).1).1).2), h⟩ else (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2)) (Deck n J) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) t) n) x) j₀) J
    (by
      (set_option backward.isDefEq.respectTransparency false in
       have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q30 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _
         (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q28 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 J q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q27 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q4 (q13.run i)) → q6 (q13.run i))
         (q15 : Rep q13.stage x q14) => have q25 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q6 (q13.run (q16.run i))) (q18 : Rep q16.stage j₀ q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ J _ (fun i => q6 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q7 q13) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2
         (q13.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q3 q13) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q5 q13) q16) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) (Deck n J) _ x _ (fun i => q14 (q16.run i)) q21 (Rep.reidx q15 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q17 q22 q18 :);
         have q24 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q23 (Rep.reidx (Rep.reidx q7 q13) q16) :); (Transfer.doneBase q16.stage _ q24 :) :);
         (Transfer.discharge _ _ _ _ _ (Rep.reidx q7 q13) q25 :) :); (Transfer.discharge _ _ (Deck n J) _ _ q12 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
       exact Transfer.doneClose _ _ q34))

@[simp] theorem cap_write (j₀ : J) (x : Deck n J) (t : ℕˢ) (j : J) :
    cap j₀ (write x t j) t = cap j₀ x t := by
  (suffices q0 : ∀ {n : ℕ} {J : Type} (t : ℕ) (j : J) (x : Fin n → J) (j₀ : J), (fun i => if i.val < t then (fun i => if i.val = t then j else x i) i else j₀) = fun i => if i.val < t then x i else j₀ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q20 := Deck n J
      have q60 := fun (q24 : ShelfModel.Stage) => have q58 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q24 t q25) => have q56 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q24 n q27) => have q31 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q27 (@Transfer.Prog.models_empty q24) q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
        Fin (q27 i)) (@Transfer.Prog.models_empty q24) q32 :); have q54 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q24 J q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q29 q33 q30 :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q53 := (fun (q36 : Reidx q24) (q37 : (i : ShelfModel.Sample) → Fin (q27 (q36.run i)) → q29 (q36.run i)) (q38 : Rep q36.stage (write x t j) q37) =>
        have q51 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → q29 (q36.run (q39.run i))) (q41 : Rep q39.stage j₀ q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q27 (q36.run
        (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q28 q36) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q29 (q36.run (q39.run i))) q42 (Rep.reidx
        (Rep.reidx q30 q36) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q25 (q36.run (q39.run i))) q43 (Rep.reidx (Rep.reidx q26 q36) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q20 _ (write x t j) _ (fun i => q37 (q39.run i)) q44 (Rep.reidx q38 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q40 q45 q41 :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q27 (q36.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _
        (fun i => q29 (q36.run (q39.run i))) q47 (Rep.reidx (Rep.reidx q30 q36) q39) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (@Transfer.Prog.fits q39.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q20 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (write x t j)) j₀) q20
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q27 (q36.run (q39.run i))⟩, q29 (q36.run (q39.run i))⟩, q25 (q36.run (q39.run i))⟩, q37 (q39.run i)⟩, q40 i⟩) q46 q49 :); (Transfer.doneBase q39.stage _ q50 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q30 q36) q51 :) :); (Transfer.discharge _ _ q20 _ _ q35 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24 Type ℕ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℕ) q58 :)
      have q100 := fun (q64 : ShelfModel.Stage) => have q98 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q64 t q65) => have q96 := (fun (q67 : ShelfModel.Sample → Type) (q68 : Rep q64 J q67) => have q95 := (fun (q69 : Reidx q64)
        (q70 : (i : ShelfModel.Sample) → q67 (q69.run i)) (q71 : Rep q69.stage j q70) => have q93 := (fun (q72 : ShelfModel.Sample → ℕ) (q73 : Rep q69.stage n q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q72
        (@Transfer.Prog.models_empty q69.stage) q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q72 i))
        (@Transfer.Prog.models_empty q69.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q67 (q69.run i)) q76 (Rep.reidx q68 q69) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q77 :); have q92 := (fun (q79 : Reidx q69.stage) (q80 : (i : ShelfModel.Sample) → Fin (q72 (q79.run i)) → q67 (q69.run (q79.run i))) (q81 : Rep q79.stage x q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ n _ (fun i => q72 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q73 q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q67 (q69.run (q79.run i))) q82 (Rep.reidx
        (Rep.reidx q68 q69) q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q65 (q69.run (q79.run i))) q83 (Rep.reidx (Rep.reidx q66 q69) q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) J _ j _ (fun i => q70 (q79.run i)) q84 (Rep.reidx q71 q79) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q20 _ x _ q80 q85 q81 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q82 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q72 (q79.run i))) (@Transfer.Prog.models_empty q79.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ J _ (fun i => q67 (q69.run (q79.run i))) q88 (Rep.reidx (Rep.reidx q68 q69) q79) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (@Transfer.Prog.fits q79.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) j) x) q20 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q72 (q79.run i)⟩, q67 (q69.run (q79.run i))⟩, q65 (q69.run (q79.run i))⟩, q70 (q79.run i)⟩, q80 i⟩) q86 q90 :); (Transfer.doneBase q79.stage _ q91 :) :); (Transfer.discharge _ _ q20 _ _ q78 q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69.stage Type ℕ) q93 :) :); (Transfer.discharge _ _ _ _ _ q68 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 1) Type) q96 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q98 :)
      have q143 := fun (q107 : ShelfModel.Stage) => have q141 := (fun (q108 : ShelfModel.Sample → ℕ) (q109 : Rep q107 t q108) => have q139 := (fun (q110 : ShelfModel.Sample → ℕ) (q111 : Rep q107 n q110) =>
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q110 (@Transfer.Prog.models_empty q107) q111 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q110 i)) (@Transfer.Prog.models_empty q107) q115 :); have q137 := (fun (q112 : ShelfModel.Sample → Type) (q113 : Rep q107 J q112) =>
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q112 q116 q113 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q117 :); have q136 := (fun (q119 : Reidx q107)
        (q120 : (i : ShelfModel.Sample) → Fin (q110 (q119.run i)) → q112 (q119.run i)) (q121 : Rep q119.stage x q120) => have q134 := (fun (q122 : Reidx q119.stage) (q123 : (i : ShelfModel.Sample) → q112 (q119.run (q122.run i)))
        (q124 : Rep q122.stage j₀ q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q110 (q119.run (q122.run i))) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q111 q119) q122) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q112 (q119.run (q122.run i))) q125 (Rep.reidx (Rep.reidx q113 q119) q122) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
        (fun i => q108 (q119.run (q122.run i))) q126 (Rep.reidx (Rep.reidx q109 q119) q122) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q20 _ x _ (fun i => q120 (q122.run i)) q127 (Rep.reidx q121 q122) :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q123 q128 q124 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q110 (q119.run (q122.run i))))
        (@Transfer.Prog.models_empty q122.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q125) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q112 (q119.run (q122.run i))) q130 (Rep.reidx
        (Rep.reidx q113 q119) q122) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q131 :); have q133 := (@Transfer.Prog.fits q122.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q20 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j₀) q20 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q110 (q119.run (q122.run i))⟩, q112 (q119.run (q122.run i))⟩, q108 (q119.run (q122.run i))⟩, q120 (q122.run i)⟩, q123 i⟩) q129 q132 :); (Transfer.doneBase q122.stage _ q133 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q113 q119) q134 :) :); (Transfer.discharge _ _ q20 _ _ q118 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 (Type 1) Type) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q107 Type ℕ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 Type ℕ) q141 :)
      have q163 := fun (q1 : ShelfModel.Stage) => have q161 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q159 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q157 := (fun (q7 : ShelfModel.Sample → ℕ)
        (q8 : Rep q1 t q7) => have q156 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i)) (q11 : Rep q9.stage j q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2
        (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q15 :); have q155 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q17.run i))) → q4 (q9.run (q17.run i))) (q19 : Rep q17.stage x q18) => have q153 := (fun (q21 : Reidx q17.stage)
        (q22 : (i : ShelfModel.Sample) → q4 (q9.run (q17.run (q21.run i)))) (q23 : Rep q21.stage j₀ q22) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q17.run (q21.run i))))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q17) q21) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q9.run (q17.run (q21.run i)))) q61 (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q9) q17) q21) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q7 (q9.run (q17.run (q21.run i)))) q62 (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q17) q21) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q10 (q17.run (q21.run i))) q63 (Rep.reidx (Rep.reidx q11 q17) q21) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.1.2 → ρ.1.1.2) q20 _ x _ (fun i => q18 (q21.run i)) q101 (Rep.reidx q19 q21) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ q102 :); have q104 := (@Transfer.Prog.models_push q21.stage
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (write x t j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q17.run (q21.run i)))⟩, q4 (q9.run (q17.run (q21.run i)))⟩, q7 (q9.run (q17.run (q21.run i)))⟩)
        (fun i i_1 => if i_1.val = q7 (q9.run (q17.run (q21.run i))) then q10 (q17.run (q21.run i)) else q18 (q21.run i) i_1) q63 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q22 q104 q23 :);
        have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q105 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q20 _ x _ (fun i => q18 (q21.run i)) q63 (Rep.reidx q19 q21) :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q22 q144 q23 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q143) _ q145 :); have q147 := (Transfer.tr_eq _ _ (cap j₀ (write x t j) t)
        (cap j₀ x t) _ _ q106 q146 :); have q151 : (∀ (q148 : ShelfModel.Sample), (fun i => if i.val < q7 (q9.run (q17.run (q21.run q148))) then (fun i => if i.val = q7 (q9.run (q17.run (q21.run q148))) then q10 (q17.run
                                         (q21.run q148)) else q18 (q21.run q148) i) i else q22 q148) = fun i => if i.val < q7 (q9.run (q17.run (q21.run q148))) then q18 (q21.run q148) i else q22 q148) := (fun (q148 : ShelfModel.Sample) =>
        let q149 := (q9.run (q17.run (q21.run q148)) :); (@q0 (q2 q149) (q4 q149) (q7 q149) (q10 (q17.run (q21.run q148))) (q18 (q21.run q148)) (q22 q148) :) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q147 q151) :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q17) q153 :) :); (Transfer.discharge _ _ q20 _ _ q16 q155 :) :); (Transfer.discharge _ _ _ _ _ q5 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q161 :)
      exact Transfer.doneClose _ _ q163); clear J n cap_write j₀ x t j; intro n J t j x j₀); funext i; grind

@[simp] theorem get_write (j₀ : J) (x : Deck n J) {t : ℕˢ} (h : t < n) (j : J) :
    get j₀ (write x t j) t = j := by (suffices q0 : ∀ {t n : ℕ}, t < n → ∀ {J : Type} (j : J) (x : Fin n → J) (j₀ : J), (if h : t < n then (fun i => if i.val = t then j else x i) ⟨t, h⟩ else j₀) = j from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q13 := GermKit.U.standard Type
                                         let q25 := Deck n J
                                         have q62 := fun (q29 : ShelfModel.Stage) => have q60 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q29 t q30) => have q58 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q29 n q32) =>
                                           have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q32 (@Transfer.Prog.models_empty q29) q33 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :);
                                           have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q32 i)) (@Transfer.Prog.models_empty q29) q37 :); have q56 := (fun (q34 : ShelfModel.Sample → Type)
                                           (q35 : Rep q29 J q34) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q34 q38 q35 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
                                           have q55 := (fun (q41 : Reidx q29) (q42 : (i : ShelfModel.Sample) → Fin (q32 (q41.run i)) → q34 (q41.run i)) (q43 : Rep q41.stage (write x t j) q42) => have q53 := (fun (q44 : Reidx q41.stage)
                                           (q45 : (i : ShelfModel.Sample) → q34 (q41.run (q44.run i))) (q46 : Rep q44.stage j₀ q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q34 (q41.run (q44.run i)))
                                           (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q35 q41) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q30 (q41.run (q44.run i))) q47
                                           (Rep.reidx (Rep.reidx q31 q41) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q32 (q41.run (q44.run i))) q48 (Rep.reidx (Rep.reidx q33 q41) q44) :);
                                           have q50 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q25 _ (write x t j) _ (fun i => q42 (q44.run i)) q49 (Rep.reidx q43 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ρ.1.1.1.2) J _ j₀ _ q45 q50 q46 :); have q52 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q51 (Rep.reidx
                                           (Rep.reidx q35 q41) q44) :); (Transfer.doneBase q44.stage _ q52 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q35 q41) q53 :) :); (Transfer.discharge _ _ q25 _ _ q40 q55 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q58 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q60 :)
                                         have q105 := fun (q69 : ShelfModel.Stage) => have q103 := (fun (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q69 t q70) => have q101 := (fun (q72 : ShelfModel.Sample → Type) (q73 : Rep q69 J q72) =>
                                           have q100 := (fun (q74 : Reidx q69) (q75 : (i : ShelfModel.Sample) → q72 (q74.run i)) (q76 : Rep q74.stage j q75) => have q98 := (fun (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q74.stage n q77) =>
                                           have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q77 (@Transfer.Prog.models_empty q74.stage) q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :);
                                           have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q77 i)) (@Transfer.Prog.models_empty q74.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ J _ (fun i => q72 (q74.run i)) q81 (Rep.reidx q73 q74) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q97 := (fun (q84 : Reidx q74.stage)
                                           (q85 : (i : ShelfModel.Sample) → Fin (q77 (q84.run i)) → q72 (q74.run (q84.run i))) (q86 : Rep q84.stage x q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
                                           q77 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q78 q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q72 (q74.run (q84.run i))) q87
                                           (Rep.reidx (Rep.reidx q73 q74) q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q70 (q74.run (q84.run i))) q88 (Rep.reidx (Rep.reidx q71 q74) q84) :);
                                           have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q75 (q84.run i)) q89 (Rep.reidx q76 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Fin ρ.1.1.1.2 → ρ.1.1.2) q25 _ x _ q85 q90 q86 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _
                                           (fun i => Fin (q77 (q84.run i))) (@Transfer.Prog.models_empty q84.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q72 (q74.run (q84.run i))) q93
                                           (Rep.reidx (Rep.reidx q73 q74) q84) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q96 := (@Transfer.Prog.fits q84.stage
                                           ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i)
                                           (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q25 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ =>
                                           ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                           (fixed ℕ) Transfer.Prog.empty n) J) t) j) x) q25 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q77 (q84.run i)⟩, q72 (q74.run (q84.run i))⟩, q70 (q74.run (q84.run i))⟩, q75 (q84.run i)⟩, q85 i⟩) q91 q95 :);
                                           (Transfer.doneBase q84.stage _ q96 :) :); (Transfer.discharge _ _ q25 _ _ q83 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74.stage Type ℕ) q98 :) :);
                                           (Transfer.discharge _ _ _ _ _ q73 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 1) Type) q101 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 Type ℕ) q103 :)
                                         have q131 := fun (q1 : ShelfModel.Stage) => have q129 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q127 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                           have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q126 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q124 := (fun
                                           (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage J q11) => have q123 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → q11 (q14.run i)) (q16 : Rep q14.stage j q15) =>
                                           have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q9) q14) :);
                                           have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q4 (q9.run (q14.run i))))
                                           (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q14.run i)) q19 (Rep.reidx q12 q14) :);
                                           have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q122 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run (q22.run i)))) → q11
                                           (q14.run (q22.run i))) (q24 : Rep q22.stage x q23) => have q120 := (fun (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q11 (q14.run (q22.run (q26.run i)))) (q28 : Rep q26.stage j₀ q27) =>
                                           have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q22) q26 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q14.run (q22.run (q26.run i))))
                                           (@Transfer.Prog.models_empty q26.stage) q63 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q14) q22) q26 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ t _ (fun i => q2 (q9.run (q14.run (q22.run (q26.run i))))) q64 q65 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q14) q22) q26 :);
                                           have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run (q22.run (q26.run i))))) q66 q67 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run (q22.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q67 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i =>
                                           q11 (q14.run (q22.run (q26.run i)))) q106 q63 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q14.run (q22.run (q26.run i))))) q107 q65 :);
                                           have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q15 (q22.run (q26.run i))) q108 (Rep.reidx (Rep.reidx q16 q22) q26) :); have q110 := (Transfer.Prog.models_push _
                                           (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q25 _ x _ (fun i => q23 (q26.run i)) q109 (@Rep.reidx _ q25 _ x q23 q24 q26) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (Transfer.doneClose _ _ q105) _ q110 :); have q112 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q25 (Transfer.Prog.push
                                           ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                           Type) q13 Transfer.Prog.empty J) t) n) (write x t j) (fun i => ⟨⟨⟨PUnit.unit, q11 (q14.run (q22.run (q26.run i)))⟩, q2 (q9.run (q14.run (q22.run (q26.run i))))⟩, q4 (q9.run (q14.run (q22.run
                                           (q26.run i))))⟩) (fun i i_1 => if i_1.val = q2 (q9.run (q14.run (q22.run (q26.run i)))) then q15 (q22.run (q26.run i)) else q23 (q26.run i) i_1) q68 q111 :);
                                           have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q27 q112 q28 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q113 :);
                                           have q115 := (Transfer.tr_eq _ _ (get j₀ (write x t j) t) _ _ _ q114 (Rep.reidx (Rep.reidx q16 q22) q26) :); have q118 := (fun (q116 : ShelfModel.Sample) => @q0 _ _ (q10 (q14.run (q22.run
                                           (q26.run q116)))) (q11 (q14.run (q22.run (q26.run q116)))) (q15 (q22.run (q26.run q116))) (q23 (q26.run q116)) (q27 q116) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q115 q118) :) :);
                                           (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q12 q14) q22) q120 :) :); (Transfer.discharge _ _ q25 _ _ q21 q122 :) :); (Transfer.discharge _ _ _ _ _ q12 q123 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q124 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 Type ℕ) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q129 :)
                                         exact Transfer.doneClose _ _ q131); clear J n get_write j₀ x t h j; intro t n h J j x j₀); simp [h]

theorem write_get (j₀ : J) (x : Deck n J) (t : ℕˢ) :
    write x t (get j₀ x t) = x := by (suffices q0 : ∀ {n : ℕ} {J : Type} (t : ℕ) (x : Fin n → J) (j₀ : J), (fun i => if i.val = t then if h : t < n then x ⟨t, h⟩ else j₀ else x i) = x from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q6 := GermKit.U.standard Type
                                         let q17 := Deck n J
                                         have q57 := fun (q21 : ShelfModel.Stage) => have q55 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 t q22) => have q53 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q21 J q24) =>
                                           have q52 := (fun (q26 : Reidx q21) (q27 : (i : ShelfModel.Sample) → q24 (q26.run i)) (q28 : Rep q26.stage (get j₀ x t) q27) => have q50 := (fun (q29 : ShelfModel.Sample → ℕ)
                                           (q30 : Rep q26.stage n q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q29 (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _
                                           (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q29 i)) (@Transfer.Prog.models_empty q26.stage) q32 :);
                                           have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q24 (q26.run i)) q33 (Rep.reidx q25 q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :);
                                           have q49 := (fun (q36 : Reidx q26.stage) (q37 : (i : ShelfModel.Sample) → Fin (q29 (q36.run i)) → q24 (q26.run (q36.run i))) (q38 : Rep q36.stage x q37) => have q39 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q29 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q30 q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i =>
                                           q24 (q26.run (q36.run i))) q39 (Rep.reidx (Rep.reidx q25 q26) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q22 (q26.run (q36.run i))) q40 (Rep.reidx
                                           (Rep.reidx q23 q26) q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ (get j₀ x t) _ (fun i => q27 (q36.run i)) q41 (Rep.reidx q28 q36) :);
                                           have q43 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q17 _ x _ q37 q42 q38 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q39 :);
                                           have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q29 (q36.run i))) (@Transfer.Prog.models_empty q36.stage) q44 :); have q46 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q6 _ J _ (fun i => q24 (q26.run (q36.run i))) q45 (Rep.reidx (Rep.reidx q25 q26) q36) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
                                           have q48 := (@Transfer.Prog.fits q36.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
                                           if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q17 (Transfer.Prog.push
                                           ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                           Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (get j₀ x t)) x) q17 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q29 (q36.run i)⟩, q24 (q26.run (q36.run i))⟩, q22 (q26.run
                                           (q36.run i))⟩, q27 (q36.run i)⟩, q37 i⟩) q43 q47 :); (Transfer.doneBase q36.stage _ q48 :) :); (Transfer.discharge _ _ q17 _ _ q35 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q26.stage Type ℕ) q50 :) :); (Transfer.discharge _ _ _ _ _ q25 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q53 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q55 :)
                                         have q94 := fun (q61 : ShelfModel.Stage) => have q92 := (fun (q62 : ShelfModel.Sample → ℕ) (q63 : Rep q61 t q62) => have q90 := (fun (q64 : ShelfModel.Sample → ℕ) (q65 : Rep q61 n q64) =>
                                           have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q64 (@Transfer.Prog.models_empty q61) q65 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :);
                                           have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q64 i)) (@Transfer.Prog.models_empty q61) q69 :); have q88 := (fun (q66 : ShelfModel.Sample → Type)
                                           (q67 : Rep q61 J q66) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q66 q70 q67 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :);
                                           have q87 := (fun (q73 : Reidx q61) (q74 : (i : ShelfModel.Sample) → Fin (q64 (q73.run i)) → q66 (q73.run i)) (q75 : Rep q73.stage x q74) => have q85 := (fun (q76 : Reidx q73.stage)
                                           (q77 : (i : ShelfModel.Sample) → q66 (q73.run (q76.run i))) (q78 : Rep q76.stage j₀ q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q66 (q73.run (q76.run i)))
                                           (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q67 q73) q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q62 (q73.run (q76.run i))) q79
                                           (Rep.reidx (Rep.reidx q63 q73) q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q64 (q73.run (q76.run i))) q80 (Rep.reidx (Rep.reidx q65 q73) q76) :);
                                           have q82 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 _ x _ (fun i => q74 (q76.run i)) q81 (Rep.reidx q75 q76) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ρ.1.1.1.2) J _ j₀ _ q77 q82 q78 :); have q84 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q83 (Rep.reidx
                                           (Rep.reidx q67 q73) q76) :); (Transfer.doneBase q76.stage _ q84 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q67 q73) q85 :) :); (Transfer.discharge _ _ q17 _ _ q72 q87 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℕ) q90 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℕ) q92 :)
                                         have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
                                           Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q114 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q6 _ J _ q4 q11 q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q112 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 t q7) => have q111 := (fun
                                           (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i)) → q4 (q14.run i)) (q16 : Rep q14.stage x q15) => have q109 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q4
                                           (q14.run (q18.run i))) (q20 : Rep q18.stage j₀ q19) => have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q18.run i)))
                                           (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q14) q18) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q14.run (q18.run i))) q58 (Rep.reidx
                                           (Rep.reidx q5 q14) q18) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q7 (q14.run (q18.run i))) q59 (Rep.reidx (Rep.reidx q8 q14) q18) :);
                                           have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q14.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q5 q14) q18) :);
                                           have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q7 (q14.run (q18.run i))) q95 (Rep.reidx (Rep.reidx q8 q14) q18) :); have q97 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q18.run i))) q96 (Rep.reidx (Rep.reidx q3 q14) q18) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q17 _ x _ (fun i =>
                                           q15 (q18.run i)) q97 (Rep.reidx q16 q18) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q19 q98 q20 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (Transfer.doneClose _ _ q94) _ q99 :); have q101 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push
                                           ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                           (fixed ℕ) Transfer.Prog.empty n) J) t) (get j₀ x t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run (q18.run i))⟩, q4 (q14.run (q18.run i))⟩, q7 (q14.run (q18.run i))⟩) (fun i => if h : q7 (q14.run
                                           (q18.run i)) < q2 (q14.run (q18.run i)) then q15 (q18.run i) ⟨q7 (q14.run (q18.run i)), h⟩ else q19 i) q60 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Fin ρ.1.1.1.2 → ρ.1.1.2) q17 _ x _ (fun i => q15 (q18.run i)) q101 (Rep.reidx q16 q18) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q102 :);
                                           have q104 := (Transfer.tr_eq _ _ (write x t (get j₀ x t)) _ _ _ q103 (Rep.reidx q16 q18) :); have q107 := (fun (q105 : ShelfModel.Sample) => @q0 (q2 (q14.run (q18.run q105))) (q4 (q14.run
                                           (q18.run q105))) (q7 (q14.run (q18.run q105))) (q15 (q18.run q105)) (q19 q105) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q104 q107) :) :); (Transfer.discharge _ _ _ _ _
                                           (Rep.reidx q5 q14) q109 :) :); (Transfer.discharge _ _ q17 _ _ q13 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 (Type 1) Type) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q116 :)
                                         exact Transfer.doneClose _ _ q118); clear J n write_get j₀ x t; intro n J t x j₀); funext i; grind

theorem cap_cap (j₀ : J) (x : Deck n J) {t s : ℕˢ} (h : t ≤ s) :
    cap j₀ (cap j₀ x s) t = cap j₀ x t := by
  (suffices q0 : ∀ {t s : ℕ}, t ≤ s → ∀ {n : ℕ} {J : Type} (x : Fin n → J) (j₀ : J), (fun i => if i.val < t then (fun i => if i.val < s then x i else j₀) i else j₀) = fun i => if i.val < t then x i else j₀ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := GermKit.U.standard Type
      let q24 := Deck n J
      have q64 := fun (q28 : ShelfModel.Stage) => have q62 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q28 t q29) => have q60 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28 n q31) => have q35 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q31 (@Transfer.Prog.models_empty q28) q32 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin n) _ (fun i =>
        Fin (q31 i)) (@Transfer.Prog.models_empty q28) q36 :); have q58 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q28 J q33) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ q33 q37 q34 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q57 := (fun (q40 : Reidx q28) (q41 : (i : ShelfModel.Sample) → Fin (q31 (q40.run i)) → q33 (q40.run i)) (q42 : Rep q40.stage (cap j₀ x s) q41) =>
        have q55 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → q33 (q40.run (q43.run i))) (q45 : Rep q43.stage j₀ q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q31 (q40.run
        (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q32 q40) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i => q33 (q40.run (q43.run i))) q46 (Rep.reidx
        (Rep.reidx q34 q40) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q29 (q40.run (q43.run i))) q47 (Rep.reidx (Rep.reidx q30 q40) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q24 _ (cap j₀ x s) _ (fun i => q41 (q43.run i)) q48 (Rep.reidx q42 q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q44 q49 q45 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ (HFin n) _ (fun i => Fin (q31 (q40.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i =>
        q33 (q40.run (q43.run i))) q51 (Rep.reidx (Rep.reidx q34 q40) q43) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q43.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (cap j₀ x s)) j₀) q24
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q31 (q40.run (q43.run i))⟩, q33 (q40.run (q43.run i))⟩, q29 (q40.run (q43.run i))⟩, q41 (q43.run i)⟩, q44 i⟩) q50 q53 :); (Transfer.doneBase q43.stage _ q54 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q34 q40) q55 :) :); (Transfer.discharge _ _ q24 _ _ q39 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q62 :)
      have q104 := fun (q68 : ShelfModel.Stage) => have q102 := (fun (q69 : ShelfModel.Sample → ℕ) (q70 : Rep q68 s q69) => have q100 := (fun (q71 : ShelfModel.Sample → ℕ) (q72 : Rep q68 n q71) => have q75 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q71 (@Transfer.Prog.models_empty q68) q72 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin n) _ (fun i =>
        Fin (q71 i)) (@Transfer.Prog.models_empty q68) q76 :); have q98 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q68 J q73) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ q73 q77 q74 :);
        have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q97 := (fun (q80 : Reidx q68) (q81 : (i : ShelfModel.Sample) → Fin (q71 (q80.run i)) → q73 (q80.run i)) (q82 : Rep q80.stage x q81) =>
        have q95 := (fun (q83 : Reidx q80.stage) (q84 : (i : ShelfModel.Sample) → q73 (q80.run (q83.run i))) (q85 : Rep q83.stage j₀ q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q71 (q80.run
        (q83.run i))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q72 q80) q83) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i => q73 (q80.run (q83.run i))) q86 (Rep.reidx
        (Rep.reidx q74 q80) q83) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q69 (q80.run (q83.run i))) q87 (Rep.reidx (Rep.reidx q70 q80) q83) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q24 _ x _ (fun i => q81 (q83.run i)) q88 (Rep.reidx q82 q83) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q84 q89 q85 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q15 _ (HFin n) _ (fun i => Fin (q71 (q80.run (q83.run i)))) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q86) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i =>
        q73 (q80.run (q83.run i))) q91 (Rep.reidx (Rep.reidx q74 q80) q83) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q94 := (@Transfer.Prog.fits q83.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) s) x) j₀) q24 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q71 (q80.run (q83.run i))⟩, q73 (q80.run (q83.run i))⟩, q69 (q80.run (q83.run i))⟩, q81 (q83.run i)⟩, q84 i⟩) q90 q93 :); (Transfer.doneBase q83.stage _ q94 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q74 q80) q95 :) :); (Transfer.discharge _ _ q24 _ _ q79 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) Type) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℕ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q102 :)
      have q148 := fun (q112 : ShelfModel.Stage) => have q146 := (fun (q113 : ShelfModel.Sample → ℕ) (q114 : Rep q112 t q113) => have q144 := (fun (q115 : ShelfModel.Sample → ℕ) (q116 : Rep q112 n q115) =>
        have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q115 (@Transfer.Prog.models_empty q112) q116 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q119 :);
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin n) _ (fun i => Fin (q115 i)) (@Transfer.Prog.models_empty q112) q120 :); have q142 := (fun (q117 : ShelfModel.Sample → Type) (q118 : Rep q112 J q117) =>
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ q117 q121 q118 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q141 := (fun (q124 : Reidx q112)
        (q125 : (i : ShelfModel.Sample) → Fin (q115 (q124.run i)) → q117 (q124.run i)) (q126 : Rep q124.stage x q125) => have q139 := (fun (q127 : Reidx q124.stage) (q128 : (i : ShelfModel.Sample) → q117 (q124.run (q127.run i)))
        (q129 : Rep q127.stage j₀ q128) => have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q115 (q124.run (q127.run i))) (@Transfer.Prog.models_empty q127.stage) (Rep.reidx (Rep.reidx q116 q124) q127) :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i => q117 (q124.run (q127.run i))) q130 (Rep.reidx (Rep.reidx q118 q124) q127) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
        (fun i => q113 (q124.run (q127.run i))) q131 (Rep.reidx (Rep.reidx q114 q124) q127) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 _ x _ (fun i => q125 (q127.run i)) q132 (Rep.reidx q126 q127) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q128 q133 q129 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin n) _ (fun i => Fin (q115 (q124.run (q127.run i))))
        (@Transfer.Prog.models_empty q127.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q130) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i => q117 (q124.run (q127.run i))) q135 (Rep.reidx
        (Rep.reidx q118 q124) q127) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q136 :); have q138 := (@Transfer.Prog.fits q127.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) x) j₀) q24 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q115 (q124.run (q127.run i))⟩, q117 (q124.run (q127.run i))⟩, q113 (q124.run (q127.run i))⟩, q125 (q127.run i)⟩, q128 i⟩) q134 q137 :); (Transfer.doneBase q127.stage _ q138 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q118 q124) q139 :) :); (Transfer.discharge _ _ q24 _ _ q123 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 1) Type) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q112 Type ℕ) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 Type ℕ) q146 :)
      have q169 := fun (q1 : ShelfModel.Stage) => have q167 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q165 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 s q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q164 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q162 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage n q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ n _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HFin n) _ (fun i => Fin
        (q11 i)) (@Transfer.Prog.models_empty q9.stage) q17 :); have q160 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q9.stage J q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ q13 q18 q14 :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q159 := (fun (q21 : Reidx q9.stage) (q22 : (i : ShelfModel.Sample) → Fin (q11 (q21.run i)) → q13 (q21.run i)) (q23 : Rep q21.stage x q22) =>
        have q157 := (fun (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q13 (q21.run (q25.run i))) (q27 : Rep q25.stage j₀ q26) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q11 (q21.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q12 q21) q25) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ J _ (fun i => q13 (q21.run (q25.run i))) q65 (Rep.reidx
        (Rep.reidx q14 q21) q25) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q21.run (q25.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q21) q25) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q4 (q9.run (q21.run (q25.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q21) q25) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q24 _ x _ (fun i => q22 (q25.run i)) q105 (Rep.reidx q23 q25) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q26 q106 q27 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q104) _ q107 :); have q109 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type)
        (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (cap j₀ x s) (fun i => ⟨⟨⟨PUnit.unit, q11 (q21.run
        (q25.run i))⟩, q13 (q21.run (q25.run i))⟩, q2 (q9.run (q21.run (q25.run i)))⟩) (fun i i_1 => if i_1.val < q4 (q9.run (q21.run (q25.run i))) then q22 (q25.run i) i_1 else q26 i) q67 q108 :); have q110 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) J _ j₀ _ q26 q109 q27 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q110 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 _ x _ (fun i => q22
        (q25.run i)) q67 (Rep.reidx q23 q25) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q26 q149 q27 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _ q150 :);
        have q152 := (Transfer.tr_eq _ _ (cap j₀ (cap j₀ x s) t) (cap j₀ x t) _ _ q111 q151 :); have q155 := (fun (q153 : ShelfModel.Sample) => @q0 _ _ (q10 (q21.run (q25.run q153))) (q11 (q21.run (q25.run q153))) (q13 (q21.run
        (q25.run q153))) (q22 (q25.run q153)) (q26 q153) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q152 q155) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q21) q157 :) :); (Transfer.discharge _ _ q24 _ _ q20 q159 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q162 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q164 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q167 :)
      exact Transfer.doneClose _ _ q169); clear J n cap_cap j₀ x t s h; intro t s h n J x j₀); funext i; grind

theorem get_cap (j₀ : J) (x : Deck n J) {t s : ℕˢ} (h : t < s) :
    get j₀ (cap j₀ x s) t = get j₀ x t := by
  (suffices q0 : ∀ {t s : ℕ}, t < s → ∀ {J : Type} {n : ℕ} (x : Fin n → J) (j₀ : J), (if h : t < n then (fun i => if i.val < s then x i else j₀) ⟨t, h⟩ else j₀) = if h : t < n then x ⟨t, h⟩ else j₀ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := GermKit.U.standard Type
      let q24 := Deck n J
      have q61 := fun (q28 : ShelfModel.Stage) => have q59 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q28 t q29) => have q57 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28 n q31) => have q35 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q31 (@Transfer.Prog.models_empty q28) q32 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i =>
        Fin (q31 i)) (@Transfer.Prog.models_empty q28) q36 :); have q55 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q28 J q33) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q33 q37 q34 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q54 := (fun (q40 : Reidx q28) (q41 : (i : ShelfModel.Sample) → Fin (q31 (q40.run i)) → q33 (q40.run i)) (q42 : Rep q40.stage (cap j₀ x s) q41) =>
        have q52 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → q33 (q40.run (q43.run i))) (q45 : Rep q43.stage j₀ q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q33 (q40.run
        (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q34 q40) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q29 (q40.run (q43.run i))) q46 (Rep.reidx
        (Rep.reidx q30 q40) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q31 (q40.run (q43.run i))) q47 (Rep.reidx (Rep.reidx q32 q40) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2 → ρ.1.1.2) q24 _ (cap j₀ x s) _ (fun i => q41 (q43.run i)) q48 (Rep.reidx q42 q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q44 q49 q45 :); have q51 := (Transfer.Prog.fits _ (fun ρ =>
        ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q50 (Rep.reidx (Rep.reidx q34 q40) q43) :); (Transfer.doneBase q43.stage _ q51 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q34 q40) q52 :) :); (Transfer.discharge _ _ q24 _ _ q39 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q59 :)
      have q101 := fun (q65 : ShelfModel.Stage) => have q99 := (fun (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q65 s q66) => have q97 := (fun (q68 : ShelfModel.Sample → ℕ) (q69 : Rep q65 n q68) => have q72 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q68 (@Transfer.Prog.models_empty q65) q69 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i =>
        Fin (q68 i)) (@Transfer.Prog.models_empty q65) q73 :); have q95 := (fun (q70 : ShelfModel.Sample → Type) (q71 : Rep q65 J q70) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q70 q74 q71 :);
        have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q94 := (fun (q77 : Reidx q65) (q78 : (i : ShelfModel.Sample) → Fin (q68 (q77.run i)) → q70 (q77.run i)) (q79 : Rep q77.stage x q78) =>
        have q92 := (fun (q80 : Reidx q77.stage) (q81 : (i : ShelfModel.Sample) → q70 (q77.run (q80.run i))) (q82 : Rep q80.stage j₀ q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q68 (q77.run
        (q80.run i))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q69 q77) q80) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q70 (q77.run (q80.run i))) q83 (Rep.reidx
        (Rep.reidx q71 q77) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q66 (q77.run (q80.run i))) q84 (Rep.reidx (Rep.reidx q67 q77) q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ρ.1.2) q24 _ x _ (fun i => q78 (q80.run i)) q85 (Rep.reidx q79 q80) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q81 q86 q82 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ (HFin n) _ (fun i => Fin (q68 (q77.run (q80.run i)))) (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q83) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i =>
        q70 (q77.run (q80.run i))) q88 (Rep.reidx (Rep.reidx q71 q77) q80) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (@Transfer.Prog.fits q80.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val < ρ.1.1.2 then ρ.1.2 i else ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) s) x) j₀) q24 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q68 (q77.run (q80.run i))⟩, q70 (q77.run (q80.run i))⟩, q66 (q77.run (q80.run i))⟩, q78 (q80.run i)⟩, q81 i⟩) q87 q90 :); (Transfer.doneBase q80.stage _ q91 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q71 q77) q92 :) :); (Transfer.discharge _ _ q24 _ _ q76 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q65 Type ℕ) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℕ) q99 :)
      have q144 := fun (q111 : ShelfModel.Stage) => have q142 := (fun (q112 : ShelfModel.Sample → ℕ) (q113 : Rep q111 t q112) => have q140 := (fun (q114 : ShelfModel.Sample → ℕ) (q115 : Rep q111 n q114) =>
        have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q114 (@Transfer.Prog.models_empty q111) q115 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q114 i)) (@Transfer.Prog.models_empty q111) q119 :); have q138 := (fun (q116 : ShelfModel.Sample → Type) (q117 : Rep q111 J q116) =>
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q116 q120 q117 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q137 := (fun (q123 : Reidx q111)
        (q124 : (i : ShelfModel.Sample) → Fin (q114 (q123.run i)) → q116 (q123.run i)) (q125 : Rep q123.stage x q124) => have q135 := (fun (q126 : Reidx q123.stage) (q127 : (i : ShelfModel.Sample) → q116 (q123.run (q126.run i)))
        (q128 : Rep q126.stage j₀ q127) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q116 (q123.run (q126.run i))) (@Transfer.Prog.models_empty q126.stage) (Rep.reidx (Rep.reidx q117 q123) q126) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q112 (q123.run (q126.run i))) q129 (Rep.reidx (Rep.reidx q113 q123) q126) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q114 (q123.run (q126.run i))) q130 (Rep.reidx (Rep.reidx q115 q123) q126) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q24 _ x _ (fun i => q124 (q126.run i)) q131 (Rep.reidx q125 q126) :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q127 q132 q128 :); have q134 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q133
        (Rep.reidx (Rep.reidx q117 q123) q126) :); (Transfer.doneBase q126.stage _ q134 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q117 q123) q135 :) :); (Transfer.discharge _ _ q24 _ _ q122 q137 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 (Type 1) Type) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 Type ℕ) q140 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 Type ℕ) q142 :)
      have q165 := fun (q1 : ShelfModel.Stage) => have q163 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q161 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 s q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q160 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q158 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage J q11) => have q156 := (fun (q14 : ShelfModel.Sample → ℕ)
        (q15 : Rep q9.stage n q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q9.stage) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q14 i)) (@Transfer.Prog.models_empty q9.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q11 q18 q12 :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q155 := (fun (q21 : Reidx q9.stage) (q22 : (i : ShelfModel.Sample) → Fin (q14 (q21.run i)) → q11 (q21.run i)) (q23 : Rep q21.stage x q22) =>
        have q153 := (fun (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q11 (q21.run (q25.run i))) (q27 : Rep q25.stage j₀ q26) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q21.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q12 q21) q25) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q21.run (q25.run i)))) q62 (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q9) q21) q25) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q21.run (q25.run i))) q63 (Rep.reidx (Rep.reidx q15 q21) q25) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q21.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q15 q21) q25) :); have q103 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ J _ (fun i => q11 (q21.run (q25.run i))) q102 (Rep.reidx (Rep.reidx q12 q21) q25) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q4 (q9.run (q21.run (q25.run i)))) q103
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q21) q25) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) q24 _ x _ (fun i => q22 (q25.run i)) q104 (Rep.reidx q23 q25) :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j₀ _ q26 q105 q27 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ q106 :); have q108 := (@Transfer.Prog.models_push q25.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty J) t) n) (cap j₀ x s) (fun i => ⟨⟨⟨PUnit.unit, q11 (q21.run (q25.run i))⟩, q2 (q9.run (q21.run (q25.run i)))⟩, q14 (q21.run (q25.run i))⟩) (fun i i_1 =>
        if i_1.val < q4 (q9.run (q21.run (q25.run i))) then q22 (q25.run i) i_1 else q26 i) q64 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q26 q108 q27 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q61) _ q109 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q24 _ x _ (fun i => q22 (q25.run i)) q64 (Rep.reidx q23 q25) :); have q146 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.2) J _ j₀ _ q26 q145 q27 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q144) _ q146 :); have q148 := (Transfer.tr_eq _ _ (get j₀ (cap j₀ x s) t) (get j₀ x t) _ _ q110 q147 :); have q151 := (fun
        (q149 : ShelfModel.Sample) => @q0 _ _ (q10 (q21.run (q25.run q149))) (q11 (q21.run (q25.run q149))) (q14 (q21.run (q25.run q149))) (q22 (q25.run q149)) (q26 q149) :); (Transfer.doneBase q25.stage _
        (Transfer.finish _ _ q148 q151) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q12 q21) q153 :) :); (Transfer.discharge _ _ q24 _ _ q20 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q156 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q158 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q161 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q163 :)
      exact Transfer.doneClose _ _ q165); clear J n get_cap j₀ x t s h; intro t s h J n x j₀); split_ifs <;> simp_all

theorem get_write_ne (j₀ : J) (x : Deck n J) {t s : ℕˢ} (h : t ≠ s) (j : J) :
    get j₀ (write x s j) t = get j₀ x t := by (suffices q0 : ∀ {t s : ℕ}, ¬t = s → ∀ {J : Type} {n : ℕ} (j : J) (x : Fin n → J) (j₀ : J), (if h : t < n then (fun i => if i.val = s then j else x i) ⟨t, h⟩ else j₀) = if h : t < n then x
                                                 ⟨t, h⟩ else j₀ from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q11 := GermKit.U.standard Type
                                                  let q25 := Deck n J
                                                  have q62 := fun (q29 : ShelfModel.Stage) => have q60 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q29 t q30) => have q58 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q29 n q32) =>
                                                    have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q32 (@Transfer.Prog.models_empty q29) q33 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :);
                                                    have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (HFin n) _ (fun i => Fin (q32 i)) (@Transfer.Prog.models_empty q29) q37 :); have q56 := (fun (q34 : ShelfModel.Sample → Type)
                                                    (q35 : Rep q29 J q34) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ q34 q38 q35 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
                                                    have q55 := (fun (q41 : Reidx q29) (q42 : (i : ShelfModel.Sample) → Fin (q32 (q41.run i)) → q34 (q41.run i)) (q43 : Rep q41.stage (write x s j) q42) => have q53 := (fun
                                                    (q44 : Reidx q41.stage) (q45 : (i : ShelfModel.Sample) → q34 (q41.run (q44.run i))) (q46 : Rep q44.stage j₀ q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _
                                                    (fun i => q34 (q41.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q35 q41) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
                                                    (fun i => q30 (q41.run (q44.run i))) q47 (Rep.reidx (Rep.reidx q31 q41) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q32 (q41.run
                                                    (q44.run i))) q48 (Rep.reidx (Rep.reidx q33 q41) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q25 _ (write x s j) _ (fun i => q42 (q44.run i)) q49
                                                    (Rep.reidx q43 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q45 q50 q46 :); have q52 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ =>
                                                    if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q51 (Rep.reidx (Rep.reidx q35 q41) q44) :); (Transfer.doneBase q44.stage _ q52 :) :); (Transfer.discharge _ _ _ _ _
                                                    (Rep.reidx q35 q41) q53 :) :); (Transfer.discharge _ _ q25 _ _ q40 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q56 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q60 :)
                                                  have q105 := fun (q69 : ShelfModel.Stage) => have q103 := (fun (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q69 s q70) => have q101 := (fun (q72 : ShelfModel.Sample → Type)
                                                    (q73 : Rep q69 J q72) => have q100 := (fun (q74 : Reidx q69) (q75 : (i : ShelfModel.Sample) → q72 (q74.run i)) (q76 : Rep q74.stage j q75) => have q98 := (fun (q77 : ShelfModel.Sample → ℕ)
                                                    (q78 : Rep q74.stage n q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q77 (@Transfer.Prog.models_empty q74.stage) q78 :);
                                                    have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (HFin n) _ (fun i => Fin (q77 i))
                                                    (@Transfer.Prog.models_empty q74.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q72 (q74.run i)) q81 (Rep.reidx q73 q74) :);
                                                    have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q97 := (fun (q84 : Reidx q74.stage) (q85 : (i : ShelfModel.Sample) → Fin (q77 (q84.run i)) → q72 (q74.run
                                                    (q84.run i))) (q86 : Rep q84.stage x q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q77 (q84.run i)) (@Transfer.Prog.models_empty q84.stage)
                                                    (Rep.reidx q78 q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q72 (q74.run (q84.run i))) q87 (Rep.reidx (Rep.reidx q73 q74) q84) :);
                                                    have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q70 (q74.run (q84.run i))) q88 (Rep.reidx (Rep.reidx q71 q74) q84) :);
                                                    have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q75 (q84.run i)) q89 (Rep.reidx q76 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Fin ρ.1.1.1.2 → ρ.1.1.2) q25 _ x _ q85 q90 q86 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _
                                                    (HFin n) _ (fun i => Fin (q77 (q84.run i))) (@Transfer.Prog.models_empty q84.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q72 (q74.run
                                                    (q84.run i))) q93 (Rep.reidx (Rep.reidx q73 q74) q84) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q96 := (@Transfer.Prog.fits q84.stage
                                                    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i)
                                                    (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q25 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
                                                    (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q11
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) s) j) x) q25 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q77 (q84.run i)⟩, q72 (q74.run (q84.run i))⟩, q70 (q74.run
                                                    (q84.run i))⟩, q75 (q84.run i)⟩, q85 i⟩) q91 q95 :); (Transfer.doneBase q84.stage _ q96 :) :); (Transfer.discharge _ _ q25 _ _ q83 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q74.stage Type ℕ) q98 :) :); (Transfer.discharge _ _ _ _ _ q73 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 1) Type) q101 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 Type ℕ) q103 :)
                                                  have q149 := fun (q116 : ShelfModel.Stage) => have q147 := (fun (q117 : ShelfModel.Sample → ℕ) (q118 : Rep q116 t q117) => have q145 := (fun (q119 : ShelfModel.Sample → ℕ)
                                                    (q120 : Rep q116 n q119) => have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q119 (@Transfer.Prog.models_empty q116) q120 :);
                                                    have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (HFin n) _ (fun i => Fin (q119 i))
                                                    (@Transfer.Prog.models_empty q116) q124 :); have q143 := (fun (q121 : ShelfModel.Sample → Type) (q122 : Rep q116 J q121) => have q126 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q11 _ J _ q121 q125 q122 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q126 :); have q142 := (fun (q128 : Reidx q116)
                                                    (q129 : (i : ShelfModel.Sample) → Fin (q119 (q128.run i)) → q121 (q128.run i)) (q130 : Rep q128.stage x q129) => have q140 := (fun (q131 : Reidx q128.stage)
                                                    (q132 : (i : ShelfModel.Sample) → q121 (q128.run (q131.run i))) (q133 : Rep q131.stage j₀ q132) => have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q121
                                                    (q128.run (q131.run i))) (@Transfer.Prog.models_empty q131.stage) (Rep.reidx (Rep.reidx q122 q128) q131) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
                                                    (fun i => q117 (q128.run (q131.run i))) q134 (Rep.reidx (Rep.reidx q118 q128) q131) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q119 (q128.run
                                                    (q131.run i))) q135 (Rep.reidx (Rep.reidx q120 q128) q131) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q25 _ x _ (fun i => q129 (q131.run i)) q136
                                                    (Rep.reidx q130 q131) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q132 q137 q133 :); have q139 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ =>
                                                    if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q138 (Rep.reidx (Rep.reidx q122 q128) q131) :); (Transfer.doneBase q131.stage _ q139 :) :);
                                                    (Transfer.discharge _ _ _ _ _ (Rep.reidx q122 q128) q140 :) :); (Transfer.discharge _ _ q25 _ _ q127 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116
                                                    (Type 1) Type) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 Type ℕ) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 Type ℕ) q147 :)
                                                  have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q168 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 s q4) =>
                                                    have q6 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q167 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬q2 (q7.run i) = q4 (q7.run i)) =>
                                                    have q165 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q7.stage J q9) => have q163 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q7.stage n q12) => have q162 := (fun
                                                    (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q9 (q14.run i)) (q16 : Rep q14.stage j q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12
                                                    (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :);
                                                    have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (HFin n) _ (fun i => Fin (q12 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) q18 :);
                                                    have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q9 (q14.run i)) q19 (Rep.reidx q10 q14) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                    ρ.1.2 → ρ.2) _ _ q20 :); have q161 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Fin (q12 (q14.run (q22.run i))) → q9 (q14.run (q22.run i)))
                                                    (q24 : Rep q22.stage x q23) => have q159 := (fun (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q9 (q14.run (q22.run (q26.run i)))) (q28 : Rep q26.stage j₀ q27) =>
                                                    have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q14) q22) q26 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q9 (q14.run (q22.run (q26.run i))))
                                                    (@Transfer.Prog.models_empty q26.stage) q63 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q22) q26 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                    (fixed ℕ) _ t _ (fun i => q2 (q7.run (q14.run (q22.run (q26.run i))))) q64 q65 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q22) q26 :);
                                                    have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q14.run (q22.run (q26.run i)))) q66 q67 :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q5 q7) q14) q22) q26 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q14.run (q22.run (q26.run i))))
                                                    (@Transfer.Prog.models_empty q26.stage) q67 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ J _ (fun i => q9 (q14.run (q22.run (q26.run i)))) q107 q63 :);
                                                    have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q4 (q7.run (q14.run (q22.run (q26.run i))))) q108 q106 :); have q110 := (Transfer.Prog.models_push _
                                                    (fun ρ => ρ.1.2) J _ j _ (fun i => q15 (q22.run (q26.run i))) q109 (Rep.reidx (Rep.reidx q16 q22) q26) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Fin ρ.1.1.1.2 → ρ.1.1.2) q25 _ x _ (fun i => q23 (q26.run i)) q110 (@Rep.reidx _ q25 _ x q23 q24 q26) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (Transfer.doneClose _ _ q105) _ q111 :); have q113 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) q25
                                                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                    Type) q11 Transfer.Prog.empty J) t) n) (write x s j) (fun i => ⟨⟨⟨PUnit.unit, q9 (q14.run (q22.run (q26.run i)))⟩, q2 (q7.run (q14.run (q22.run (q26.run i))))⟩, q12 (q14.run (q22.run
                                                    (q26.run i)))⟩) (fun i i_1 => if i_1.val = q4 (q7.run (q14.run (q22.run (q26.run i)))) then q15 (q22.run (q26.run i)) else q23 (q26.run i) i_1) q68 q112 :);
                                                    have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q27 q113 q28 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q114 :);
                                                    have q150 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q25 _ x _ (fun i => q23 (q26.run i)) q68 (@Rep.reidx _ q25 _ x q23 q24 q26) :);
                                                    have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j₀ _ q27 q150 q28 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q149) _ q151 :);
                                                    have q153 := (Transfer.tr_eq _ _ (get j₀ (write x s j) t) (get j₀ x t) _ _ q115 q152 :);
                                                    have q157 : (∀ (q154 : ShelfModel.Sample), (if h : q2 (q7.run (q14.run (q22.run (q26.run q154)))) < q12 (q14.run (q22.run (q26.run q154))) then (fun i => if i.val = q4 (q7.run (q14.run
                                                      (q22.run (q26.run q154)))) then q15 (q22.run (q26.run q154)) else q23 (q26.run q154) i) ⟨q2 (q7.run (q14.run (q22.run (q26.run q154)))), h⟩ else q27 q154) = if h : q2 (q7.run (q14.run
                                                      (q22.run (q26.run q154)))) < q12 (q14.run (q22.run (q26.run q154))) then q23 (q26.run q154) ⟨q2 (q7.run (q14.run (q22.run (q26.run q154)))), h⟩ else q27 q154) := (fun
                                                    (q154 : ShelfModel.Sample) => let q155 := (q14.run (q22.run (q26.run q154)) :); (@q0 _ _ (q8 q155) (q9 q155) (q12 q155) (q15 (q22.run (q26.run q154))) (q23 (q26.run q154))
                                                    (q27 q154) :) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q153 q157) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q10 q14) q22) q159 :) :);
                                                    (Transfer.discharge _ _ q25 _ _ q21 q161 :) :); (Transfer.discharge _ _ _ _ _ q10 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q163 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q165 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q167 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q1 Type ℕ) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q170 :)
                                                  exact Transfer.doneClose _ _ q172); clear J n get_write_ne j₀ x t s h j; intro t s h J n j x j₀); split_ifs <;> simp_all

theorem refresh [Testable (Deck n J)] [Testable J] [Nonempty J]
    (t : ℕˢ) (f : Deck n J → G.R) (lf : Legal f) :
    ravg f = ravg fun x => ravg fun j => f (write x t j) := by
  rcases lt_or_ge t n with h|h
  · let j : J := Classical.ofNonempty
    exact ravg_refresh (lr := by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) × ρ.1.1.1.2) (fun ρ => ρ.1.1.1.1.2) (fun ρ =>
                                   if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) t) n) J_1) ‹Plot x›) (legal_auto j J_1)))
      (lw := by exact fun I => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2)
                  (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push
      ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) J_2) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))
      (lf := by exact fun I => lf I) (fun x => get j x t) _ (by
      generalize j = k
      (suffices q0 : ∀ (x13 : ℕ), ∀ {x14 : ℕ}, (@LT.lt ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT x13 x14) → ∀ {J : Type} (k : J) (i : Fin x14 → J) (j : J), (fun i_1 => if i_1.val = x13 then if h : x13 < x14 then i
         ⟨x13, h⟩ else k else (fun i_2 => if i_2.val = x13 then j else i i_2) i_1) = i from (by
          set_option backward.isDefEq.respectTransparency false in
          let q13 := GermKit.U.standard Type
          let q23 := Deck n J
          have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q170 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q169 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q167 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage J q11) => have q166 := (fun (q14 : Reidx q9.stage)
            (q15 : (i : ShelfModel.Sample) → q11 (q14.run i)) (q16 : Rep q14.stage k q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
            (Rep.reidx (Rep.reidx q5 q9) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q4 (q9.run (q14.run i))))
            (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q14.run i)) q19 (Rep.reidx q12 q14) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q20 :); have q160 := (fun (q22 : Obj.El q23) (q24 : Reidx q14.stage) (q25 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run (q24.run i)))) → q11 (q14.run (q24.run i))) (q26 : Rep q24.stage q22 q25) =>
            have q107 := (fun (q74 : ShelfModel.Stage) => have q105 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q74 t q75) => have q103 := (fun (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q74 n q77) =>
            have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q77 (@Transfer.Prog.models_empty q74) q78 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :);
            have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q77 i)) (@Transfer.Prog.models_empty q74) q82 :); have q101 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q74 J q79) =>
            have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q79 q83 q80 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q100 := (fun (q86 : Reidx q74)
            (q87 : (i : ShelfModel.Sample) → Fin (q77 (q86.run i)) → q79 (q86.run i)) (q88 : Rep q86.stage q22 q87) => have q98 := (fun (q89 : Reidx q86.stage) (q90 : (i : ShelfModel.Sample) → q79 (q86.run (q89.run i)))
            (q91 : Rep q89.stage k q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q79 (q86.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx (Rep.reidx q80 q86) q89) :);
            have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q75 (q86.run (q89.run i))) q92 (Rep.reidx (Rep.reidx q76 q86) q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
            (fun i => q77 (q86.run (q89.run i))) q93 (Rep.reidx (Rep.reidx q78 q86) q89) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q23 _ q22 _ (fun i => q87 (q89.run i)) q94 (Rep.reidx q88 q89) :);
            have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ k _ q90 q95 q91 :); have q97 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.2) (fun ρ => if h : ρ.1.1.1.2 < ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2, h⟩ else ρ.2) _ J _ q96
            (Rep.reidx (Rep.reidx q80 q86) q89) :); (Transfer.doneBase q89.stage _ q97 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q80 q86) q98 :) :); (Transfer.discharge _ _ q23 _ _ q85 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q74 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℕ) q105 :) :); have q158 := (fun
            (q27 : Obj.El J) (q28 : Reidx q24.stage) (q29 : (i : ShelfModel.Sample) → q11 (q14.run (q24.run (q28.run i)))) (q30 : Rep q28.stage q27 q29) => have q67 := (fun (q31 : ShelfModel.Stage) => have q65 := (fun
            (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 t q32) => have q63 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q31 J q34) => have q62 := (fun (q36 : Reidx q31) (q37 : (i : ShelfModel.Sample) → q34 (q36.run i))
            (q38 : Rep q36.stage (get k q22 t) q37) => have q60 := (fun (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q36.stage n q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q39
            (@Transfer.Prog.models_empty q36.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q39 i))
            (@Transfer.Prog.models_empty q36.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q34 (q36.run i)) q43 (Rep.reidx q35 q36) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q44 :); have q59 := (fun (q46 : Reidx q36.stage) (q47 : (i : ShelfModel.Sample) → Fin (q39 (q46.run i)) → q34 (q36.run (q46.run i))) (q48 : Rep q46.stage (write q22 t q27) q47) =>
            have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q39 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q40 q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _
            (fun i => q34 (q36.run (q46.run i))) q49 (Rep.reidx (Rep.reidx q35 q36) q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q32 (q36.run (q46.run i))) q50 (Rep.reidx
            (Rep.reidx q33 q36) q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ (get k q22 t) _ (fun i => q37 (q46.run i)) q51 (Rep.reidx q38 q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
            Fin ρ.1.1.1.2 → ρ.1.1.2) q23 _ (write q22 t q27) _ q47 q52 q48 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin
            (q39 (q46.run i))) (@Transfer.Prog.models_empty q46.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q34 (q36.run (q46.run i))) q55 (Rep.reidx (Rep.reidx q35 q36) q46) :);
            have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ =>
            Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q23 (Transfer.Prog.push
            ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (get k q22 t)) (write q22 t q27)) q23 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q39 (q46.run i)⟩, q34 (q36.run (q46.run i))⟩, q32 (q36.run (q46.run i))⟩, q37
            (q46.run i)⟩, q47 i⟩) q53 q57 :); (Transfer.doneBase q46.stage _ q58 :) :); (Transfer.discharge _ _ q23 _ _ q45 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type ℕ) q60 :) :);
            (Transfer.discharge _ _ _ _ _ q35 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q65 :) :); have q68 := (Rep.reidx
            (Rep.reidx (Rep.reidx q12 q14) q24) q28 :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q14) q24) q28 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run
            (q24.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q14.run (q24.run (q28.run i)))) q70 q68 :); have q72 := (Rep.reidx
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q14) q24) q28 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q14.run (q24.run (q28.run i))))) q71 q72 :);
            have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q11 (q14.run (q24.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q68 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ t _ (fun i => q2 (q9.run (q14.run (q24.run (q28.run i))))) q108 q72 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run (q24.run (q28.run i))))) q109 q69 :);
            have q111 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) q23 _ q22 _ (fun i => q25 (q28.run i)) q110 (Rep.reidx q26 q28) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ k _ (fun i => q15
            (q24.run (q28.run i))) q111 (Rep.reidx (Rep.reidx q16 q24) q28) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q112 :); have q114 := (@Transfer.Prog.models_push q28.stage
            ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (get k q22 t) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q14.run (q24.run (q28.run i))))⟩, q11 (q14.run (q24.run (q28.run i)))⟩, q2 (q9.run (q14.run
            (q24.run (q28.run i))))⟩) (fun i => if h : q2 (q9.run (q14.run (q24.run (q28.run i)))) < q4 (q9.run (q14.run (q24.run (q28.run i)))) then q25 (q28.run i) ⟨q2 (q9.run (q14.run (q24.run (q28.run i)))), h⟩ else q15 (q24.run
            (q28.run i))) q73 q113 :); have q151 := (fun (q115 : ShelfModel.Stage) => have q149 := (fun (q116 : ShelfModel.Sample → ℕ) (q117 : Rep q115 t q116) => have q147 := (fun (q118 : ShelfModel.Sample → Type)
            (q119 : Rep q115 J q118) => have q146 := (fun (q120 : Reidx q115) (q121 : (i : ShelfModel.Sample) → q118 (q120.run i)) (q122 : Rep q120.stage q27 q121) => have q144 := (fun (q123 : ShelfModel.Sample → ℕ)
            (q124 : Rep q120.stage n q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q123 (@Transfer.Prog.models_empty q120.stage) q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q123 i)) (@Transfer.Prog.models_empty q120.stage) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q13 _ J _ (fun i => q118 (q120.run i)) q127 (Rep.reidx q119 q120) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q128 :); have q143 := (fun (q130 : Reidx q120.stage)
            (q131 : (i : ShelfModel.Sample) → Fin (q123 (q130.run i)) → q118 (q120.run (q130.run i))) (q132 : Rep q130.stage q22 q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q123 (q130.run i))
            (@Transfer.Prog.models_empty q130.stage) (Rep.reidx q124 q130) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q118 (q120.run (q130.run i))) q133 (Rep.reidx (Rep.reidx q119 q120) q130) :);
            have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q116 (q120.run (q130.run i))) q134 (Rep.reidx (Rep.reidx q117 q120) q130) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q27 _
            (fun i => q121 (q130.run i)) q135 (Rep.reidx q122 q130) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q23 _ q22 _ q131 q136 q132 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q133 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q123 (q130.run i))) (@Transfer.Prog.models_empty q130.stage) q138 :); have q140 := (Transfer.Prog.models_push _
            (fun ρ => Type) q13 _ J _ (fun i => q118 (q120.run (q130.run i))) q139 (Rep.reidx (Rep.reidx q119 q120) q130) :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q140 :);
            have q142 := (@Transfer.Prog.fits q130.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
            if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
            (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
            (fixed ℕ) Transfer.Prog.empty n) J) t) q27) q22) q23 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q123 (q130.run i)⟩, q118 (q120.run (q130.run i))⟩, q116 (q120.run (q130.run i))⟩, q121 (q130.run i)⟩, q131 i⟩) q137 q141 :);
            (Transfer.doneBase q130.stage _ q142 :) :); (Transfer.discharge _ _ q23 _ _ q129 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120.stage Type ℕ) q144 :) :); (Transfer.discharge _ _ _ _ _ q119 q146 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115 (Type 1) Type) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115 Type ℕ) q149 :) :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2) J _ q27 _ q29 q73 q30 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q23 _ q22 _ (fun i => q25 (q28.run i)) q152 (Rep.reidx q26 q28) :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q151) _ q153 :); have q155 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q23 (Transfer.Prog.push
            ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q13
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) (get k q22 t)) (write q22 t q27) (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q9.run (q14.run (q24.run (q28.run i))))⟩, q11 (q14.run (q24.run (q28.run i)))⟩, q2
            (q9.run (q14.run (q24.run (q28.run i))))⟩, if h : q2 (q9.run (q14.run (q24.run (q28.run i)))) < q4 (q9.run (q14.run (q24.run (q28.run i)))) then q25 (q28.run i) ⟨q2 (q9.run (q14.run (q24.run (q28.run i)))), h⟩ else q15 (q24.run
            (q28.run i))⟩) (fun i i_1 => if i_1.val = q2 (q9.run (q14.run (q24.run (q28.run i)))) then q29 i else q25 (q28.run i) i_1) q114 q154 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q155 :);
            (Transfer.tr_eq _ _ (write (write q22 t q27) t (get k q22 t)) _ _ _ q156 (Rep.reidx q26 q28) :) :); (@Transfer.tr_all q24.stage J (fun i => q11 (q14.run (q24.run i))) (fun j => write (write q22 t j) t (get k q22 t) = q22)
            (fun i j => (fun i_1 => if i_1.val = q2 (q9.run (q14.run (q24.run i))) then if h : q2 (q9.run (q14.run (q24.run i))) < q4 (q9.run (q14.run (q24.run i))) then q25 i ⟨q2 (q9.run (q14.run (q24.run i))), h⟩ else q15
            (q24.run i) else if i_1.val = q2 (q9.run (q14.run (q24.run i))) then j else q25 i i_1) = q25 i) (Rep.reidx (Rep.reidx q12 q14) q24) q158 :) :); have q161 := (@Transfer.tr_all q14.stage q23 (fun i => Fin (q4 (q9.run
            (q14.run i))) → q11 (q14.run i)) (fun i => ∀ (j : Obj.El J), write (write i t j) t (get k i t) = i) (fun i i_1 => ∀ (j : q11 (q14.run i)), (fun i_2 => if i_2.val = q2 (q9.run (q14.run i)) then if h : q2 (q9.run (q14.run i)) < q4
            (q9.run (q14.run i)) then i_1 ⟨q2 (q9.run (q14.run i)), h⟩ else q15 i else if i_2.val = q2 (q9.run (q14.run i)) then j else i_1 i_2) = i_1) q21 q160 :); have q164 := (fun (q162 : ShelfModel.Sample) => @q0 _ _ (q10
            (q14.run q162)) (q11 (q14.run q162)) (q15 q162) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q161 q164) :) :); (Transfer.discharge _ _ _ _ _ q12 q166 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q9.stage (Type 1) Type) q167 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q170 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q172 :)
          exact Transfer.doneClose _ _ q174); rename_i qc2 qc1 qc0; clear J n refresh qc2 qc1 qc0 t f lf h j k; intro t n h J k); intro x _; funext i; grind)
      (fun x => get_write _ x h) _
  have w (x : Deck n J) j : write x t j = x := by (suffices q0 : ∀ {x13 : ℕ}, ∀ (x14 : ℕ), (@LE.le ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE x13 x14) → ∀ {J : Type} (j : J) (x : Fin x13 → J), (fun i =>
                                                     if i.val = x14 then j else x i) = x from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q60 := fun (q24 : ShelfModel.Stage) => have q58 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q24 t q25) => have q56 := (fun (q27 : ShelfModel.Sample → Type)
                                                        (q28 : Rep q24 J q27) => have q55 := (fun (q29 : Reidx q24) (q30 : (i : ShelfModel.Sample) → q27 (q29.run i)) (q31 : Rep q29.stage j q30) => have q53 := (fun
                                                        (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q29.stage n q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q32 (@Transfer.Prog.models_empty q29.stage) q33 :);
                                                        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin
                                                        (q32 i)) (@Transfer.Prog.models_empty q29.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q27 (q29.run i)) q36
                                                        (Rep.reidx q28 q29) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q52 := (fun (q39 : Reidx q29.stage) (q40 : (i : ShelfModel.Sample) → Fin (q32
                                                        (q39.run i)) → q27 (q29.run (q39.run i))) (q41 : Rep q39.stage x q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q32 (q39.run i))
                                                        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q33 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q27 (q29.run
                                                        (q39.run i))) q42 (Rep.reidx (Rep.reidx q28 q29) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q25 (q29.run (q39.run i))) q43 (Rep.reidx
                                                        (Rep.reidx q26 q29) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q30 (q39.run i)) q44 (Rep.reidx q31 q39) :);
                                                        have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck n J) _ x _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :);
                                                        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q32 (q39.run i))) (@Transfer.Prog.models_empty q39.stage) q47 :);
                                                        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q27 (q29.run (q39.run i))) q48 (Rep.reidx (Rep.reidx q28 q29) q39) :);
                                                        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q39.stage
                                                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i =>
                                                        if i.val = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck n J)
                                                        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) t) j) x) (Deck n J) (fun i =>
                                                        ⟨⟨⟨⟨⟨PUnit.unit, q32 (q39.run i)⟩, q27 (q29.run (q39.run i))⟩, q25 (q29.run (q39.run i))⟩, q30 (q39.run i)⟩, q40 i⟩) q46 q50 :); (Transfer.doneBase q39.stage _ q51 :) :);
                                                        (Transfer.discharge _ _ (Deck n J) _ _ q38 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type ℕ) q53 :) :); (Transfer.discharge _ _ _ _ _ q28 q55 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℕ) q58 :)
                                                      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q76 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                        (fixed ℕ) _ t _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q75 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                        (q9.run i) ≤ q4 (q9.run i)) => have q73 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage J q11) => have q72 := (fun (q13 : Reidx q9.stage)
                                                        (q14 : (i : ShelfModel.Sample) → q11 (q13.run i)) (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run
                                                        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :);
                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q9.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q17 :);
                                                        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q11 (q13.run i)) q18 (Rep.reidx q12 q13) :);
                                                        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q71 := (fun (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q13.run
                                                        (q21.run i)))) → q11 (q13.run (q21.run i))) (q23 : Rep q21.stage x q22) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q13.run
                                                        (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q21) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ J _ (fun i => q11 (q13.run (q21.run i))) q61 (Rep.reidx (Rep.reidx q12 q13) q21) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
                                                        (fun i => q4 (q9.run (q13.run (q21.run i)))) q62 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q13) q21) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q14
                                                        (q21.run i)) q63 (Rep.reidx q15 q21) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck n J) _ x _ q22 q64 q23 :);
                                                        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 _ _ (q10 (q13.run (q21.run q67))) (q11 (q13.run
                                                        (q21.run q67))) (q14 (q21.run q67)) (q22 q67) :); have q70 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (write x t j) _ _ _ q66 q23) q69 :); (Transfer.doneBase q21.stage _ q70 :) :);
                                                        (Transfer.discharge _ _ (Deck n J) _ _ q20 q71 :) :); (Transfer.discharge _ _ _ _ _ q12 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage
                                                        (Type 1) Type) q73 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q76 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
                                                      exact Transfer.doneClose _ _ q80); rename_i qc2 qc1 qc0; clear J n refresh qc2 qc1 qc0 t f lf h x j; intro n t h J j x); funext i; grind
  simp [w]

end Deck

end OAI.NumberTheory.EllipticRank.SAM
