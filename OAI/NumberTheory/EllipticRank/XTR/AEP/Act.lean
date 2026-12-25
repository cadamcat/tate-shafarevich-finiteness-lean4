-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Tape
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical

/-! Block action. Does not depend on readings or entropy.
B source repetitions inside an arbitrary payload P.
Identity outside. -/

variable (S P : Type) (B : ℕ)

def copies := Nat.card P / Nat.card S ^ B
abbrev Block := (Fin B → S) × Fin (copies S P B)

/-- Pack as many copies of the replicated source as possible
(for nonempty source). -/
def place [Finite S] [Finite P] : Block S P B ↪ P := Classical.choice (by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite P
  apply Function.Embedding.nonempty_of_card_le
  simpa [Block,copies,Nat.card_eq_fintype_card] using
    Nat.mul_div_le (Fintype.card P) (Fintype.card S ^ B))

def onBlock : Perm S →* Perm (Block S P B) where
  toFun p := prodCongr (arrowCongr (Equiv.refl _) p) (Equiv.refl _)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Hom, identity outside the block. -/
def act : Perm S →* Perm P :=
  if _ : Finite S then
    if _ : Finite P then
      (Perm.viaEmbeddingHom (place S P B)).comp (onBlock S P B)
    else 1
  else 1

variable [s : Finite S] [p : Finite P]
lemma act_place g x :
    act S P B g (place S P B x) = place S P B (onBlock S P B g x) := by
  rw [act, dif_pos s, dif_pos p]
  exact Perm.viaEmbedding_apply ..

open NSA
/-- Internal version of `act`. -/
def hact (S P : Obj.{0}) (B : ℕˢ) (g : HPerm S) : HPerm P :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Perm (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => DFunLike.coe (act
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) g) (HPerm P) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :);
         have q25 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 P q4) => have q23 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 B q6) => have q22 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) ≃ q2
         (q11.run i)) (q13 : Rep q11.stage g q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ B _ (fun i => q6
         (q11.run i)) q15 (Rep.reidx q7 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ g _ q12 q16 q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _
         (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q4 (q11.run i)) q18 (Rep.reidx q5 q11) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Perm ρ.1.1.2) (fun ρ =>
         DFunLike.coe (act ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) g) (HPerm P) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q4 (q11.run i)⟩, q6 (q11.run i)⟩, q12 i⟩) q17 q20 :); (Transfer.doneBase q11.stage _ q21 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q10 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
       exact Transfer.doneClose _ _ q29))

@[simp] theorem hact_one (S P B) : hact S P B 1 = 1 := by
  (suffices q0 : ∀ (x4 : Type), ∀ (x5 : Type), ∀ (x6 : ℕ), @Eq (x4 ≃ x4) (DFunLike.coe (act x5 x4 x6) (Equiv.refl x5)) (Equiv.refl x4) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q36 := fun (q8 : ShelfModel.Stage) => have q34 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q8 S q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q9 q15 q10 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q16 :);
        have q32 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q8 P q11) => have q30 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q8 B q13) => have q29 := (fun (q18 : Reidx q8) (q19 : (i : ShelfModel.Sample) → q9 (q18.run i) ≃ q9
        (q18.run i)) (q20 : @Rep q18.stage (HPerm S) (fun i => q9 (q18.run i) ≃ q9 (q18.run i)) 1 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q9 (q18.run i))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q10 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q11 (q18.run i)) q21 (Rep.reidx q12 q18) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ B _ (fun i => q13 (q18.run i)) q22 (Rep.reidx q14 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ 1 _ q19 q23 q20 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q11 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q12 q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ P _ (fun i => q11 (q18.run i)) q25 (Rep.reidx q12 q18) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q18.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Perm ρ.1.1.2) (fun ρ => DFunLike.coe (act ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ)
        (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) 1) (HPerm P) (fun i => ⟨⟨⟨⟨PUnit.unit, q9 (q18.run i)⟩, q11 (q18.run i)⟩, q13 (q18.run i)⟩, q19 i⟩) q24 q27 :);
        (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q17 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8
        (Type 1) Type) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 1) Type) q34 :)
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 P q2) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 P) _ q43 :); have q50 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ P _ q2 q37 q3 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 S) _ q37 :); have q48 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 B q6) =>
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ B _ q6 q38 q7 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ 1 _ (fun i => Equiv.refl (q4 i)) q39 q40 :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q41 :); have q46 := (fun (q45 : ShelfModel.Sample) => q0 (q2 q45) (q4 q45) (q6 q45) :); have q47 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (hact S P B 1) _ _ _ q42 q44) q46 :); (Transfer.doneBase q1 _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); clear S P B; intro P S B); exact map_one (act ..)

theorem hact_mul (S P B g h) :
    hact S P B (g*h) = hact S P B g * hact S P B h := by
  (suffices q0 : ∀ (P S : Type) (B : ℕ) (h g : S ≃ S), Eq (α := P ≃ P) (DFunLike.coe (β := fun (x : Perm S) => Perm P) (act S P B) (Equiv.trans h g) : Perm P) (Equiv.trans (β := P) (DFunLike.coe (β := fun (x : Perm S) => Perm P)
     (act S P B) h) (DFunLike.coe (β := fun (x : Perm S) => Perm P) (act S P B) g) : P ≃ P) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q48 := fun (q20 : ShelfModel.Stage) => have q46 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 S q21) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q21 q27 q22 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :);
        have q44 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q20 P q23) => have q42 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q20 B q25) => have q41 := (fun (q30 : Reidx q20) (q31 : (i : ShelfModel.Sample) → q21
        (q30.run i) ≃ q21 (q30.run i)) (q32 : Rep q30.stage (g * h) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q21 (q30.run i)) (@Transfer.Prog.models_empty q30.stage)
        (Rep.reidx q22 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q23 (q30.run i)) q33 (Rep.reidx q24 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ B _ (fun i => q25 (q30.run i)) q34 (Rep.reidx q26 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ (g * h) _ q31 q35 q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ P _ (fun i => q23 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q24 q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q23
        (q30.run i)) q37 (Rep.reidx q24 q30) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q30.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Perm ρ.1.1.2) (fun ρ => DFunLike.coe (act ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ)
        (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) (g * h)) (HPerm P) (fun i => ⟨⟨⟨⟨PUnit.unit, q21 (q30.run i)⟩, q23 (q30.run i)⟩, q25 (q30.run i)⟩, q31 i⟩) q36 q39 :);
        (Transfer.doneBase q30.stage _ q40 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q29 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20
        (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q46 :)
      have q59 := @hetrans._proof_1 P P P (hact S P B h) (hact S P B g)
      have q88 := fun (q60 : ShelfModel.Stage) => have q86 := (fun (q61 : ShelfModel.Sample → Type) (q62 : Rep q60 S q61) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q61
        (@Transfer.Prog.models_empty q60) q62 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q61 q67 q62 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q68 :);
        have q84 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q60 P q63) => have q82 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q60 B q65) => have q81 := (fun (q70 : Reidx q60) (q71 : (i : ShelfModel.Sample) → q61
        (q70.run i) ≃ q61 (q70.run i)) (q72 : Rep q70.stage h q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q61 (q70.run i)) (@Transfer.Prog.models_empty q70.stage)
        (Rep.reidx q62 q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q63 (q70.run i)) q73 (Rep.reidx q64 q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ B _ (fun i => q65 (q70.run i)) q74 (Rep.reidx q66 q70) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ h _ q71 q75 q72 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ P _ (fun i => q63 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q64 q70) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q63
        (q70.run i)) q77 (Rep.reidx q64 q70) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q78 :); have q80 := (@Transfer.Prog.fits q70.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Perm ρ.1.1.2) (fun ρ => DFunLike.coe (act ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ)
        (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) h) (HPerm P) (fun i => ⟨⟨⟨⟨PUnit.unit, q61 (q70.run i)⟩, q63 (q70.run i)⟩, q65 (q70.run i)⟩, q71 i⟩) q76 q79 :);
        (Transfer.doneBase q70.stage _ q80 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q69 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type ℕ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60
        (Type 1) Type) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 1) Type) q86 :)
      have q122 := fun (q94 : ShelfModel.Stage) => have q120 := (fun (q95 : ShelfModel.Sample → Type) (q96 : Rep q94 S q95) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q95
        (@Transfer.Prog.models_empty q94) q96 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q95 q101 q96 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q102 :);
        have q118 := (fun (q97 : ShelfModel.Sample → Type) (q98 : Rep q94 P q97) => have q116 := (fun (q99 : ShelfModel.Sample → ℕ) (q100 : Rep q94 B q99) => have q115 := (fun (q104 : Reidx q94) (q105 : (i : ShelfModel.Sample) → q95
        (q104.run i) ≃ q95 (q104.run i)) (q106 : Rep q104.stage g q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q95 (q104.run i)) (@Transfer.Prog.models_empty q104.stage)
        (Rep.reidx q96 q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q97 (q104.run i)) q107 (Rep.reidx q98 q104) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ B _ (fun i => q99 (q104.run i)) q108 (Rep.reidx q100 q104) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ g _ q105 q109 q106 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ P _ (fun i => q97 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q98 q104) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i =>
        q97 (q104.run i)) q111 (Rep.reidx q98 q104) :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q112 :); have q114 := (@Transfer.Prog.fits q104.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Perm ρ.1.1.2) (fun ρ => DFunLike.coe (act ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ)
        (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) g) (HPerm P) (fun i => ⟨⟨⟨⟨PUnit.unit, q95 (q104.run i)⟩, q97 (q104.run i)⟩, q99 (q104.run i)⟩, q105 i⟩) q110 q113 :);
        (Transfer.doneBase q104.stage _ q114 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q103 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94 Type ℕ) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94
        (Type 1) Type) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94 (Type 1) Type) q120 :)
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 P q2) => have q134 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q132 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 B q6) => have q131 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q4 (q11.run i) ≃ q4
        (q11.run i)) (q13 : Rep q11.stage h q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q15 :);
        have q130 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q4 (q11.run (q17.run i)) ≃ q4 (q11.run (q17.run i))) (q19 : Rep q17.stage g q18) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q4 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q11) q17) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ P _ (fun i => q2 (q11.run (q17.run i))) q49 (Rep.reidx (Rep.reidx q3 q11) q17) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ B _ (fun i => q6 (q11.run (q17.run i))) q50 (Rep.reidx
        (Rep.reidx q7 q11) q17) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q11.run (q17.run i))) q49 (Rep.reidx (Rep.reidx q5 q11) q17) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q11.run (q17.run i))) q52 (Rep.reidx (Rep.reidx q5 q11) q17) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 ≃ ρ.1.2) (HEquiv S S) _ h _ (fun i => q12 (q17.run i)) q53 (Rep.reidx q13 q17) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv S S) _ g _ q18 q54 q19 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 S S S h g) _ q55 :); have q57 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) P) B) (g * h) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩, q6 (q11.run (q17.run i))⟩) (fun i => Equiv.trans (q12 (q17.run i)) (q18 i)) q51 q56 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q57 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ (@Transfer.Prog.models_push _ _ _ _ _ h _ _ q51
        (Rep.reidx q13 q17)) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ P _ (fun i => q2 (q11.run (q17.run i))) q90 (Rep.reidx (Rep.reidx q3 q11) q17) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ P _ (fun i => q2 (q11.run (q17.run i))) q91 (Rep.reidx (Rep.reidx q3 q11) q17) :); have q93 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        ρ.1.1.2 ≃ ρ.1.2) (HEquiv P P) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) P) P) (hact S P B h) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩) (fun i =>
        DFunLike.coe (act (q4 (q11.run (q17.run i))) (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i)))) (q12 (q17.run i))) q92 q89 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q122) _
        (@Transfer.Prog.models_push _ _ _ _ _ g _ q18 q51 q19) :); have q124 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv P P)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv P P) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) P) P) (hact S P B h)) (hact S P B g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
        (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩, DFunLike.coe (act (q4 (q11.run (q17.run i))) (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i)))) (q12 (q17.run i))⟩) (fun i => DFunLike.coe (act (q4
        (q11.run (q17.run i))) (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i)))) (q18 i)) q93 q123 :); have q125 := (Transfer.tr_eq _ _ (hact S P B (g * h)) (hact S P B g * hact S P B h) _ _ q58
        (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q124) :); have q128 := (fun (q126 : ShelfModel.Sample) => q0 (q2 (q11.run (q17.run q126))) (q4 (q11.run (q17.run q126))) (q6 (q11.run (q17.run q126))) (q12 (q17.run q126)) (q18 q126) :);
        (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q125 q128) :) :); (Transfer.discharge _ _ (HPerm S) _ _ q16 q130 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q10 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q136 :)
      exact Transfer.doneClose _ _ q138); clear S P B g h; intro P S B h g); exact map_mul (act ..) _ _
