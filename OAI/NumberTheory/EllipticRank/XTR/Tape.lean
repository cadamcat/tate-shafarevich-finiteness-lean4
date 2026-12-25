-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.HPerm
public import OAI.NumberTheory.RankCircuits.NSA.HMeasure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR
open NSA

abbrev Bit := fixed Bool
/-- Bit packet (one tape letter). -/
abbrev Packet (U : Obj.{0}) := U ⟶ᵢ Bit
abbrev Tape (U R : Obj.{0}) := R ⟶ᵢ Packet U
/-- List of packets each decorated with one inert bit. -/
abbrev Lane (I : Obj.{0}) (n : ℕˢ) := HFin n ⟶ᵢ (Packet I ×ᵢ Bit)
/-- Recoding menu to test. -/
abbrev Menu (U : Obj.{0}) := HFinset (HPerm (Packet U))

variable {U : Obj.{0}}

/-- Reindex a packet; bit at u moves to g u. -/
def sew (g : HPerm U) : HPerm (Packet U) :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => ((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool)) (fun ρ => Equiv.arrowCongr (delta% ρ.2) (Equiv.refl Bool))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) ≃ (delta% ρ.2)) (HPerm U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) g) (HPerm (Packet U)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q18 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage g q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q10 (@Transfer.tr_std q7.stage Type Bool) :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q7.run i) → Bool)
         (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q7.run i) → Bool) q13 q12 :); have q15 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) _ g _ q8 q10 q9 :); have q17 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ =>
         (ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr ρ.2 (Equiv.refl Bool)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty U) g) (HPerm (Packet U)) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q16 q15 :); (Transfer.doneBase q7.stage _ q17 :) :); (Transfer.discharge _ _ (HPerm U) _ _ q6 q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
       exact Transfer.doneClose _ _ q21))

/-- Apply recoding throughout. -/
def align {R : Obj.{0}} (g : HPerm (Packet U)) : HPerm (Tape U R) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (((delta% ρ.2) → Bool) ≃ ((delta% ρ.2) → Bool))) (fun ρ =>
    ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2))
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ((delta% ρ.2) → Bool) ≃ ((delta% ρ.2) → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R) U) g) (HPerm (Tape U R)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q4 (@Transfer.tr_std q1 Type Bool) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1) q6 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 i → Bool) q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q26 := (fun
         (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → (q2 (q10.run i) → Bool) ≃ (q2 (q10.run i) → Bool)) (q12 : Rep q10.stage g q11) => have q24 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q10.stage R q13) =>
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ q13 (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _
         (fun i => q2 (q10.run i)) q15 (Rep.reidx q3 q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) _ g _ q11 q16 q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q10.run i) → Bool) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10)) (@Transfer.tr_std _ Type Bool))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q13 i → q2 (q10.run i) → Bool) (@Transfer.Prog.models_empty q10.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _
         (fun i => q13 i → q2 (q10.run i) → Bool) q20 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q10.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty R) U) g) (HPerm (Tape U R)) (fun i => ⟨⟨⟨PUnit.unit, q13 i⟩, q2 (q10.run i)⟩, q11 i⟩) q17 q22 :); (Transfer.doneBase q10.stage _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q10.stage (Type 1) Type) q24 :) :); (Transfer.discharge _ _ (HPerm (Packet U)) _ _ q9 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
       exact Transfer.doneClose _ _ q30))

/-- Per-item simultaneous recoding; inert bit untouched. -/
def relay {n} (g : HPerm (Packet U)) : HPerm (Lane U n) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × (((delta% ρ.2) → Bool) ≃ ((delta% ρ.2) → Bool))) (fun ρ => (Fin (delta% (delta% (delta% ρ.1).1).2) → ((delta% (delta% ρ.1).2) → Bool) × Bool) ≃ (Fin
    (delta% (delta% (delta% ρ.1).1).2) → ((delta% (delta% ρ.1).2) → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin (delta% (delta% (delta% ρ.1).1).2))) (Equiv.prodCongr (delta% ρ.2) (Equiv.refl Bool))) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ((delta% ρ.2) → Bool) ≃ ((delta% ρ.2) → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    ℕ) (fixed ℕ) Transfer.Prog.empty n) U) g) (HPerm (Lane U n)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i =>
         q2 i → Bool) q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q32 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → (q2 (q11.run i) → Bool) ≃ (q2 (q11.run i) → Bool))
         (q13 : Rep q11.stage g q12) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q11.run i) → Bool) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11)) (@Transfer.tr_std _ Type Bool))) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q21 (@Transfer.tr_std q11.stage Type Bool) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q30 := (fun
         (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11.stage n q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ U _ (fun i => q2 (q11.run i)) q16 (Rep.reidx q3 q11) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) _ g _ q12 q17 q13 :);
         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q14 i)) (@Transfer.Prog.models_empty q11.stage) q19 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (Packet U) Bit) _ (fun i => (q2 (q11.run i) → Bool) × Bool) q20 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
         have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Lane U n) _ (fun i => Fin (q14 i) → (q2 (q11.run i) → Bool) × Bool) (@Transfer.Prog.models_empty q11.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ (Lane U n) _ (fun i => Fin (q14 i) → (q2 (q11.run i) → Bool) × Bool) q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q29 := (@Transfer.Prog.fits q11.stage
         ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.1.2))
         (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) U) g) (HPerm (Lane U n)) (fun i => ⟨⟨⟨PUnit.unit, q14 i⟩, q2 (q11.run i)⟩, q12 i⟩) q18 q28 :); (Transfer.doneBase q11.stage _ q29 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q30 :) :); (Transfer.discharge _ _ (HPerm (Packet U)) _ _ q10 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
       exact Transfer.doneClose _ _ q36))

/-- Stabilizes partition by reading bit set s. -/
def Preserves (g : HPerm (Packet U)) (s : HFinset U) : Prop :=
  ∀ x y, (∀ u ∈ s, g x u = g y u) ↔ (∀ u ∈ s, x u = y u)

/-- Acts on reading or the complement, possibly controlled by reading. -/
def Pure (g : HPerm (Packet U)) (s : HFinset U) : Prop :=
  Preserves g s ∧
    ((∀ x u, u ∈ s → g x u = x u) ∨ (∀ x u, u ∉ s → g x u = x u))

def himage (g : HPerm U) (s : HFinset U) : HFinset U :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Finset.map (Equiv.toEmbedding (delta% (delta% ρ.1).2))
    (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) ≃ (delta% ρ.2))
    (HPerm U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) g) s) (HFinset U) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ U _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) ≃ q2 (q4.run (q10.run i))) (q12 : Rep q10.stage g q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q4.run
         (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) _ g _ q11 q13 q12 :); have q15 := (Transfer.Prog.models_push _
         (fun ρ => Finset ρ.1.2) (HFinset U) _ s _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q13 :); have q17 := (@Transfer.Prog.fits q10.stage
         ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.map (Equiv.toEmbedding ρ.1.2) ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ =>
         Finset ρ.1.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) g) s) (HFinset U) (fun i =>
         ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q11 i⟩, q5 (q10.run i)⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (HPerm U) _ _ q9 q18 :) :); (Transfer.discharge _ _ (HFinset U) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
       exact Transfer.doneClose _ _ q23))

def oppSet [h : HFinite U] (s : HFinset U) : HFinset U :=
  Transfer.Prog.read { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2) // Finite (delta% (delta% ρ.1).2) } (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2) // Finite (delta% (delta% ρ.1).2) }) => Finset
    (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2) // Finite (delta% (delta% ρ.1).2) }) => Set.Finite.toFinset (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) hpb0
       have q2 := @Subtype.finite _ q1 (Membership.mem (SetLike.coe hpb0.val.snd)ᶜ)
       exact @Set.toFinite _ _ q2))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2) // Finite (delta% (delta% ρ.1).2) }), Set.Finite (SetLike.coe (delta% (delta% ρ.1).2))ᶜ) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2)) => Finite (delta% (delta% ρ.1).2)) (HFinite U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finset (delta% ρ.2)) (HFinset U) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) s) h) (HFinset U) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.tr_fact (IsHFinite U) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q18 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q16 := (fun (q7 : Reidx q5.stage)
         (q8 : (i : ShelfModel.Sample) → Finset (q2 (q5.run (q7.run i)))) (q9 : Rep q7.stage s q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q5.run (q7.run i)))
         (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ s _ q8 q11 q9 :); have q13 := (@Transfer.Prog.models_assumeProof q7.stage
         ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty U) s) h (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run i))⟩, q8 i⟩) (fun (q10 : ShelfModel.Sample) => q6 (q7.run q10)) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Finset ρ.2) _ _ q11 :); have q15 := (@Transfer.Prog.fits q7.stage ({ ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 }) (fun ρ => Finset ρ.1.1.2) (fun
         (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2 // Finite ρ.1.2 }) => @Set.Finite.toFinset ρ.1.1.2 ((SetLike.coe ρ.1.2)ᶜ) (@Set.toFinite ρ.1.1.2 ((SetLike.coe ρ.1.2)ᶜ) (@Subtype.finite ρ.1.1.2 ρ.2 (Membership.mem
         (SetLike.coe ρ.1.2)ᶜ)))) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) (HFinite U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) s) h) (HFinset U) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run i))⟩, q8 i⟩, q6 (q7.run i)⟩) q13 q14 :);
         (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx q1 _ _ U q2 q3 q5))) q16 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
       exact Transfer.doneClose _ _ q21))

instance packet_nonempty : Nonempty (Packet U) := by (suffices q0 : ∀ {U : Type}, Nonempty (U → Bool) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                           (GermKit.U.standard Type) _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i =>
                                                           Bool) q4 (@Transfer.tr_std q1 Type Bool) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ (Transfer.tr_nonempty
                                                           (Packet U) _ q6) (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q9 :)
                                                         exact Transfer.doneClose _ _ q11); clear U packet_nonempty; intro U); infer_instance
instance tape_nonempty (R) : Nonempty (Tape U R) := by (suffices q0 : ∀ (R : Type) {U : Type}, Nonempty (R → U → Bool) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                             (GermKit.U.standard Type) _ R _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 U q4) =>
                                                             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _
                                                             (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q7 (@Transfer.tr_std q1 Type Bool) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
                                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q4 i → Bool) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _
                                                             (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :); have q14 := (Transfer.finish _ _ (Transfer.tr_nonempty
                                                             (Tape U R) _ q11) q13 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                                           exact Transfer.doneClose _ _ q19); clear U tape_nonempty R; intro R U); infer_instance
instance lane_nonempty (n) : Nonempty (Lane U n) := by (suffices q0 : ∀ (n : ℕ) {U : Type}, Nonempty (Fin n → (U → Bool) × Bool) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                             (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 U q4) =>
                                                             have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _
                                                             (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q4 i → Bool)
                                                             (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q12
                                                             (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                             (GermKit.U.standard Type) _ (ProdObj (Packet U) Bit) _ (fun i => (q4 i → Bool) × Bool) q8 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                                             have q18 := (fun (q17 : ShelfModel.Sample) => @q0 (q2 q17) (q4 q17) :); have q19 := (Transfer.finish _ _ (Transfer.tr_nonempty (Lane U n) _ q16) q18 :);
                                                             (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                           exact Transfer.doneClose _ _ q24); clear U lane_nonempty n; intro n U); infer_instance

end OAI.NumberTheory.RankCircuits.XTR
