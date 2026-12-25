-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.First
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Chord

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

/-- 0-1 page. -/
def Binary (v : Weights) := ∀ i, v i = 0 ∨ v i = 1

theorem binary_ones : Binary ones := by intro; simp

def marks (b : Bit) (v : Weights) (n : ℕˢ) : Reads :=
  Transfer.Prog.read ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin (delta% (delta% ρ.1).2) → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ =>
    {p | (delta% p.1) = (delta% (delta% (delta% ρ.1).1).2) ∧ (delta% (delta% ρ.1).2) (delta% p.2) = 1 ∧ (delta% p.2).val < (delta% ρ.2)}) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin (delta% (delta% ρ.1).2) → ℤ))
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin (delta% (delta% ρ.1).2) → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (QN 506000000)) b) v) n) Reads (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 b q2) => have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) =>
         have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q8
         (@Transfer.tr_std q1 Type ℤ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q28 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q4 (q11.run i)) → ℤ)
         (q13 : Rep q11.stage v q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q2 (q11.run i)) q16 (Rep.reidx q3 q11) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ q12 q17 q13 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type Bool) :); have q21 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 (q11.run i))) q20 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage)
         (Rep.reidx q5 q11))) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q4
         (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q23 :); have q26 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11.stage n q14) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q14 q18 q15 :); have q25 := (@Transfer.Prog.fits q11.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset
         (Bool × Fin ρ.1.1.1.2)) (fun ρ => {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2}) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
         (QN 506000000)) b) v) n) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q11.run i)⟩, q2 (q11.run i)⟩, q12 i⟩, q14 i⟩) q19 q24 :); (Transfer.doneBase q11.stage _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q11.stage Type ℕ) q26 :) :); (Transfer.discharge _ _ Weights _ _ q10 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q31 :)
       exact Transfer.doneClose _ _ q33))

theorem marks_zero (b v) : marks b v 0 = ∅ := by (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : Bool), ∀ (x5 : Fin capture → ℤ), @Eq (Finset (Bool × Fin capture)) (@Finset.filter (Bool × Fin capture) (fun (p : Bool × Fin capture) => @And
                                                    (p.1 = x4) (@And (x5 p.2 = 1) (@LT.lt ℕ _ p.2.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)))) _ Finset.univ) ∅ from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     let q6 := GermKit.U.standard Type
                                                     have q47 := fun (q15 : ShelfModel.Stage) => have q45 := (fun (q16 : ShelfModel.Sample → Bool) (q17 : Rep q15 b q16) => have q43 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q15
                                                       (QN 506000000) q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q18 (@Transfer.Prog.models_empty q15) q19 :); have q21 := (Transfer.Prog.rep_readType _
                                                       (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q18 i)) (@Transfer.Prog.models_empty q15) q21 :);
                                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q22 (@Transfer.tr_std q15 Type ℤ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ q23 :); have q42 := (fun (q25 : Reidx q15) (q26 : (i : ShelfModel.Sample) → Fin (q18 (q25.run i)) → ℤ) (q27 : Rep q25.stage v q26) =>
                                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q18 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q19 q25) :);
                                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q16 (q25.run i)) q30 (Rep.reidx q17 q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Fin ρ.1.2 → ℤ) Weights _ v _ q26 q31 q27 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q25.stage)
                                                       (@Transfer.tr_std q25.stage Type Bool) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q18 (q25.run i))) q34
                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q19 q25))) :);
                                                       have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q18
                                                       (q25.run i))) (@Transfer.Prog.models_empty q25.stage) q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q37 :); have q40 := (fun (q28 : ShelfModel.Sample → ℕ)
                                                       (q29 : @Rep q25.stage (fixed ℕ) (fun i => ℕ) 0 q28) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ q28 q32 q29 :); have q39 := (@Transfer.Prog.fits q25.stage
                                                       ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ => {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2})
                                                       (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ =>
                                                       Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                                       (QN 506000000)) b) v) 0) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q18 (q25.run i)⟩, q16 (q25.run i)⟩, q26 i⟩, q28 i⟩) q33 q38 :); (Transfer.doneBase q25.stage _ q39 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q40 :) :); (Transfer.discharge _ _ Weights _ _ q24 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q15 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Bool) q45 :)
                                                     have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) q6 _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q9
                                                       (@Transfer.tr_std q1 Type ℤ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q63 := (fun (q4 : ShelfModel.Sample → Bool) (q5 : Rep q1 b q4) =>
                                                       have q62 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q12.run i)) → ℤ) (q14 : Rep q12.stage v q13) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                       (fixed ℕ) _ (QN 506000000) _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _
                                                       (fun i => q4 (q12.run i)) q48 (Rep.reidx q5 q12) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ q13 q49 q14 :);
                                                       have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q50 (@Transfer.tr_std q12.stage ℕ 0) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (Transfer.doneClose _ _ q47) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q12.stage)
                                                       (@Transfer.tr_std q12.stage Type Bool) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q12.run i))) q53
                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12))) :);
                                                       have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2
                                                       (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Pairing) _ q56 :); have q60 := (fun
                                                       (q58 : ShelfModel.Sample) => q0 (q2 (q12.run q58)) (q4 (q12.run q58)) (q13 q58) :); have q61 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (marks b v 0) _ _ _ q52 q57) q60 :);
                                                       (Transfer.doneBase q12.stage _ q61 :) :); (Transfer.discharge _ _ Weights _ _ q11 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q63 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :)
                                                     exact Transfer.doneClose _ _ q67); clear b v; intro capture b v); simp

theorem marks_mem (b v n) (u) : u ∈ marks b v n ↔
    ifst u = b ∧ v (isnd u) = 1 ∧ hval (isnd u) < n := by (suffices q0 : ∀ (capture : ℕ), ∀ (x6 : Bool), ∀ (x7 : Fin capture → ℤ), ∀ (x8 : ℕ), ∀ (x9 : Bool × Fin capture), @Iff (@Membership.mem (Bool × Fin capture) (Finset
                                                             (Bool × Fin capture)) _ ({p | p.1 = x6 ∧ x7 p.2 = 1 ∧ p.2.val < x8}) x9) (@And (x9.1 = x6) (@And (@Eq ℤ (x7 x9.2) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) (x9.2.val < x8))) from
                                                             (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              let q6 := GermKit.U.standard Type
                                                              have q61 := fun (q29 : ShelfModel.Stage) => have q59 := (fun (q30 : ShelfModel.Sample → Bool) (q31 : Rep q29 b q30) => have q57 := (fun (q32 : ShelfModel.Sample → ℕ)
                                                                (q33 : Rep q29 (QN 506000000) q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q32 (@Transfer.Prog.models_empty q29) q33 :);
                                                                have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q32 i))
                                                                (@Transfer.Prog.models_empty q29) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q36 (@Transfer.tr_std q29 Type ℤ) :);
                                                                have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q56 := (fun (q39 : Reidx q29) (q40 : (i : ShelfModel.Sample) → Fin (q32 (q39.run i)) → ℤ)
                                                                (q41 : Rep q39.stage v q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q32 (q39.run i))
                                                                (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q33 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q30 (q39.run i)) q44
                                                                (Rep.reidx q31 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ q40 q45 q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type Bool) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Type) q6 _ Bank _ (fun i => Fin (q32 (q39.run i))) q48 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q33 q39))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :);
                                                                have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q32 (q39.run i))) (@Transfer.Prog.models_empty q39.stage) q50 :);
                                                                have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q51 :); have q54 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q39.stage n q42) =>
                                                                have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q42 q46 q43 :); have q53 := (@Transfer.Prog.fits q39.stage
                                                                ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ => {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2})
                                                                (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ =>
                                                                Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                                                (QN 506000000)) b) v) n) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q32 (q39.run i)⟩, q30 (q39.run i)⟩, q40 i⟩, q42 i⟩) q47 q52 :); (Transfer.doneBase q39.stage _ q53 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage Type ℕ) q54 :) :); (Transfer.discharge _ _ Weights _ _ q38 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q29 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Bool) q59 :)
                                                              have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _
                                                                (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i =>
                                                                ℤ) q9 (@Transfer.tr_std q1 Type ℤ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q97 := (fun (q4 : ShelfModel.Sample → Bool)
                                                                (q5 : Rep q1 b q4) => have q96 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q12.run i)) → ℤ) (q14 : Rep q12.stage v q13) =>
                                                                have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Bool) :);
                                                                have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q12.run i))) q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ _ q2 q3 q12))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                ρ.1.2 × ρ.2) _ _ q18 :); have q94 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12.stage n q15) => have q93 := (fun (q20 : Reidx q12.stage)
                                                                (q21 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q12.run (q20.run i)))) (q22 : Rep q20.stage u q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _
                                                                (fun i => Bool) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type Bool) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _
                                                                (fun i => q2 (q12.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q12) q20) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Fin ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q12.run (q20.run i)))) q23 q25 :);
                                                                have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q2
                                                                (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q27 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q2 (q12.run
                                                                (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q12) q20) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q4
                                                                (q12.run (q20.run i))) q62 (Rep.reidx (Rep.reidx q5 q12) q20) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ (fun i => q13 (q20.run i)) q63
                                                                (Rep.reidx q14 q20) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q15 (q20.run i)) q64 (Rep.reidx q16 q20) :);
                                                                have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q65 :); have q67 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                Finset ρ.2) (HFinset Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Pairing) (marks b v n) (fun i => ⟨PUnit.unit, Bool × Fin (q2 (q12.run
                                                                (q20.run i)))⟩) (fun i => {p | p.1 = q4 (q12.run (q20.run i)) ∧ q13 (q20.run i) p.2 = 1 ∧ p.2.val < q15 (q20.run i)}) q28 q66 :); have q68 := (Transfer.Prog.models_push _
                                                                (fun ρ => ρ.1.2) Pairing _ u _ q21 q67 q22 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                ρ.1.2 × ρ.2) (ProdObj Bit Bank) _ u _ q21 q26 q22 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Bit Bank u) _ q70 :); have q72 := (Transfer.tr_eq _ _
                                                                (ifst u) _ _ _ q71 (Rep.reidx (Rep.reidx q5 q12) q20) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Bit Bank u) _ q70 :);
                                                                have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q2 (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q25 :);
                                                                have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q74 (@Transfer.tr_std q20.stage Type ℤ) :); have q76 := (Transfer.Prog.models_push _
                                                                (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) _ v _ (fun i => q13 (q20.run i)) q75 (Rep.reidx q14 q20) :); have q77 := (@Transfer.Prog.models_push q20.stage
                                                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Bank (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Bank
                                                                (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Bank) (fixed ℤ)) v) (isnd u)
                                                                (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q12.run (q20.run i)))⟩, ℤ⟩, q13 (q20.run i)⟩) (fun i => (q21 i).2) q76 q73 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                (@ieval._proof_1 Bank (fixed ℤ) v (isnd u)) _ q77 :); have q79 := (Transfer.tr_eq _ _ (ieval v (isnd u)) _ _ _ q78 (@Transfer.tr_std q20.stage ℤ 1) :);
                                                                have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin N) _ (fun i => Fin (q2 (q12.run (q20.run i)))) q23 q25 :); have q81 := (Transfer.Prog.models_push _
                                                                (fun ρ => ρ.1.2 × ρ.2) (ProdObj Bit (HFin N)) _ u _ q21 q80 q22 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Bit (HFin N) u) _ q81 :);
                                                                have q83 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin N) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N)
                                                                (isnd u) (fun i => ⟨PUnit.unit, q2 (q12.run (q20.run i))⟩) (fun i => (q21 i).2) q24 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N (isnd u)) _ q83 :);
                                                                have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (isnd u)) _ (fun i => (q21 i).2.val) (@Transfer.Prog.models_empty q20.stage) q84 :);
                                                                have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q15 (q20.run i)) q85 (Rep.reidx q16 q20) :); have q87 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                ρ.1.2 < ρ.2) _ _ q86 :); have q88 := (Transfer.tr_and _ _ _ _ q72 (Transfer.tr_and _ _ _ _ q79 q87) :); have q91 := (fun (q89 : ShelfModel.Sample) => q0 (q2 (q12.run
                                                                (q20.run q89))) (q4 (q12.run (q20.run q89))) (q13 (q20.run q89)) (q15 (q20.run q89)) (q21 q89) :); have q92 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q69 q88) q91 :);
                                                                (Transfer.doneBase q20.stage _ q92 :) :); (Transfer.discharge _ _ Pairing _ _ q19 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q94 :) :);
                                                                (Transfer.discharge _ _ Weights _ _ q11 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q97 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q99 :)
                                                              exact Transfer.doneClose _ _ q101); clear b v n u; intro capture b v n u); simp

open Classical in
theorem marks_step (b v i) : marks b v (hval i+1) =
    if v i = 1 then markMore (marks b v (hval i)) (ipair b i)
    else marks b v (hval i) := by
  split_ifs with h <;> (first
                        | (suffices q0 : ∀ (capture : ℕ), ∀ (x6 : Fin capture → ℤ), ∀ (x7 : Fin capture), (@Eq ℤ (x6 x7) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) → ∀ (x9 : Bool), @Eq (Finset (Bool × Fin capture)) (@Finset.filter (Bool × Fin capture) (fun (p : Bool × Fin capture) => @And (p.1 = x9) (@And (x6 p.2 = 1) (@LT.lt ℕ _ p.2.val (@HAdd.hAdd ℕ ℕ ℕ _ x7.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))) _ Finset.univ) (@insert (Bool × Fin capture) (Finset (Bool × Fin capture)) _ (x9, x7) ({p | p.1 = x9 ∧ x6 p.2 = 1 ∧ p.2.val < x7.val})) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := QN 506000000
                              let q5 := GermKit.U.standard Type
                              let q44 := hval i + 1
                              have q62 := fun (q29 : ShelfModel.Stage) => have q60 := (fun (q30 : ShelfModel.Sample → Bool) (q31 : Rep q29 b q30) => have q58 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q29 q4 q32) =>
                                have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q32 (@Transfer.Prog.models_empty q29) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :);
                                have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q32 i)) (@Transfer.Prog.models_empty q29) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _
                                (fun i => ℤ) q36 (@Transfer.tr_std q29 Type ℤ) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q57 := (fun (q39 : Reidx q29) (q40 : (i : ShelfModel.Sample) → Fin (q32
                                (q39.run i)) → ℤ) (q41 : Rep q39.stage v q40) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q32 (q39.run i)) (@Transfer.Prog.models_empty q39.stage)
                                (Rep.reidx q33 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q30 (q39.run i)) q45 (Rep.reidx q31 q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                Fin ρ.1.2 → ℤ) Weights _ v _ q40 q46 q41 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q39.stage)
                                (@Transfer.tr_std q39.stage Type Bool) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q32 (q39.run i))) q49 (@Transfer.Prog.rep_readType _ _ _ _ _
                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q33 q39))) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :);
                                have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q32 (q39.run i))) (@Transfer.Prog.models_empty q39.stage) q51 :); have q53 := (Transfer.Prog.rep_readType _
                                (fun ρ => Finset ρ.2) _ _ q52 :); have q55 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q39.stage q44 q42) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44 _ q42 q47 q43 :);
                                have q54 := (@Transfer.Prog.fits q39.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ =>
                                {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2}) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                (fixed ℕ) Transfer.Prog.empty q4) b) v) q44) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q32 (q39.run i)⟩, q30 (q39.run i)⟩, q40 i⟩, q42 i⟩) q48 q53 :); (Transfer.doneBase q39.stage _ q54 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage Type ℕ) q55 :) :); (Transfer.discharge _ _ Weights _ _ q38 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q58 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Bool) q60 :)
                              have q72 := markMore._proof_1 (marks b v (hval i)) (ipair b i)
                              have q111 := fun (q79 : ShelfModel.Stage) => have q109 := (fun (q80 : ShelfModel.Sample → Bool) (q81 : Rep q79 b q80) => have q107 := (fun (q82 : ShelfModel.Sample → ℕ) (q83 : Rep q79 q4 q82) =>
                                have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q82 (@Transfer.Prog.models_empty q79) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q84 :);
                                have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q82 i)) (@Transfer.Prog.models_empty q79) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _
                                (fun i => ℤ) q86 (@Transfer.tr_std q79 Type ℤ) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q106 := (fun (q89 : Reidx q79) (q90 : (i : ShelfModel.Sample) → Fin (q82
                                (q89.run i)) → ℤ) (q91 : Rep q89.stage v q90) => have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q82 (q89.run i)) (@Transfer.Prog.models_empty q89.stage)
                                (Rep.reidx q83 q89) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q80 (q89.run i)) q94 (Rep.reidx q81 q89) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                Fin ρ.1.2 → ℤ) Weights _ v _ q90 q95 q91 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q89.stage)
                                (@Transfer.tr_std q89.stage Type Bool) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q82 (q89.run i))) q98 (@Transfer.Prog.rep_readType _ _ _ _ _
                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q83 q89))) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :);
                                have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q82 (q89.run i))) (@Transfer.Prog.models_empty q89.stage) q100 :); have q102 := (Transfer.Prog.rep_readType _
                                (fun ρ => Finset ρ.2) _ _ q101 :); have q104 := (fun (q92 : ShelfModel.Sample → ℕ) (q93 : Rep q89.stage (hval i) q92) => have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                (hval i) _ q92 q96 q93 :); have q103 := (@Transfer.Prog.fits q89.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ =>
                                {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2}) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                (fixed ℕ) Transfer.Prog.empty q4) b) v) (hval i)) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q82 (q89.run i)⟩, q80 (q89.run i)⟩, q90 i⟩, q92 i⟩) q97 q102 :); (Transfer.doneBase q89.stage _ q103 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89.stage Type ℕ) q104 :) :); (Transfer.discharge _ _ Weights _ _ q88 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q79 Type ℕ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 Type Bool) q109 :)
                              have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 i))
                                (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q8 (@Transfer.tr_std q1 Type ℤ) :); have q10 := (Transfer.Prog.rep_readType _
                                (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q123 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i)) → ℤ) (q13 : Rep q11.stage v q12) => have q121 := (fun (q14 : Reidx q11.stage)
                                (q15 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q14.run i)))) (q16 : Rep q14.stage i q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q11.run (q14.run i)))
                                (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                Type) q5 _ Bank _ (fun i => Fin (q2 (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℤ) _ (fun i => ℤ) q19
                                (@Transfer.tr_std q14.stage Type ℤ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) _ v _ (fun i => q12 (q14.run i)) q20 (Rep.reidx q13 q14) :);
                                have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ q15 q21 q16 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bank (fixed ℤ) v i) _ q22 :);
                                have q24 := (Transfer.tr_eq _ _ (ieval v i) _ _ _ q23 (@Transfer.tr_std q14.stage ℤ 1) :); have q120 := (fun (q25 : Reidx q14.stage) (q26 : ∀ (i : ShelfModel.Sample), q12 (q14.run (q25.run i)) (q15
                                (q25.run i)) = 1) => have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q11.run (q14.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
                                (Rep.reidx q3 q11) q14) q25) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q14) q25)) (@Rep.reidx _ _ _ i q15 q16 q25)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _
                                (fun i => (q15 (q25.run i)).val) (@Transfer.Prog.models_empty q25.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q67 (@Transfer.tr_std q25.stage ℕ 1) :);
                                have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q68 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool)
                                (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type Bool) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q11.run (q14.run (q25.run i))))) q73
                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q14) q25))) :); have q118 := (fun
                                (q27 : ShelfModel.Sample → Bool) (q28 : Rep q25.stage b q27) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ q27 q63 q28 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                Fin ρ.1.2 → ℤ) Weights _ v _ (fun i => q12 (q14.run (q25.run i))) q64 (Rep.reidx (Rep.reidx q13 q14) q25) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44 _ (fun i => (q15
                                (q25.run i)).val + 1) q65 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q70 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ b _ q27 q74 q28 :);
                                have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bank _ i _ (fun i => q15 (q25.run i)) q75 (Rep.reidx q16 q25) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
                                (@ipair._proof_1 Bit Bank b i) _ q76 :); have q78 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool × Fin ρ.2) Pairing (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                (fixed ℕ) Transfer.Prog.empty q4) (ipair b i) (fun i => ⟨PUnit.unit, q2 (q11.run (q14.run (q25.run i)))⟩) (fun i => (q27 i, q15 (q25.run i))) q63 q77 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                                (Transfer.doneClose _ _ q111) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q65 q66) :); have q113 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Bool × Fin ρ.2) (fun ρ => Finset
                                (Bool × Fin ρ.1.2)) Reads (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool × Fin ρ.2) Pairing (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (ipair b i)) (marks b v
                                (hval i)) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q14.run (q25.run i)))⟩, (q27 i, q15 (q25.run i))⟩) (fun i =>
                                {p | p.1 = q27 i ∧ q12 (q14.run (q25.run i)) p.2 = 1 ∧ p.2.val < (q15 (q25.run i)).val}) q78 q112 :); have q114 := (Transfer.tr_eq _ _ (marks b v q44) (markMore (marks b v (hval i)) (ipair b i)) _ _ q71
                                (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q113) :); have q116 := (fun (q115 : ShelfModel.Sample) => q0 _ _ _ (q26 q115) (q27 q115) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q114 q116) :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type Bool) q118 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q120 :) :); (Transfer.discharge _ _ (HFin N) _ _
                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ q4 q2 q3 q11))) q121 :) :);
                                (Transfer.discharge _ _ Weights _ _ q10 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q124 :)
                              exact Transfer.doneClose _ _ q126); clear b v i h; intro capture v i h b)
                        | (suffices q0 : ∀ (capture : ℕ), ∀ (x6 : Fin capture → ℤ), ∀ (x7 : Fin capture), (@Not (@Eq ℤ (x6 x7) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1))) → ∀ (x9 : Bool), @Eq (Finset (Bool × Fin capture)) (@Finset.filter (Bool × Fin capture) (fun (p : Bool × Fin capture) => @And (p.1 = x9) (@And (x6 p.2 = 1) (@LT.lt ℕ _ p.2.val (@HAdd.hAdd ℕ ℕ ℕ _ x7.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))) _ Finset.univ) ({p | p.1 = x9 ∧ x6 p.2 = 1 ∧ p.2.val < x7.val}) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := GermKit.U.standard Type
                              let q43 := hval i + 1
                              have q61 := fun (q28 : ShelfModel.Stage) => have q59 := (fun (q29 : ShelfModel.Sample → Bool) (q30 : Rep q28 b q29) => have q57 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q28 (QN 506000000) q31) =>
                                have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q31 (@Transfer.Prog.models_empty q28) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :);
                                have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q31 i)) (@Transfer.Prog.models_empty q28) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _
                                (fun i => ℤ) q35 (@Transfer.tr_std q28 Type ℤ) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q56 := (fun (q38 : Reidx q28) (q39 : (i : ShelfModel.Sample) → Fin (q31
                                (q38.run i)) → ℤ) (q40 : Rep q38.stage v q39) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q31 (q38.run i)) (@Transfer.Prog.models_empty q38.stage)
                                (Rep.reidx q32 q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q29 (q38.run i)) q44 (Rep.reidx q30 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                Fin ρ.1.2 → ℤ) Weights _ v _ q39 q45 q40 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q38.stage)
                                (@Transfer.tr_std q38.stage Type Bool) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q31 (q38.run i))) q48 (@Transfer.Prog.rep_readType _ _ _ _ _
                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q32 q38))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :);
                                have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q31 (q38.run i))) (@Transfer.Prog.models_empty q38.stage) q50 :); have q52 := (Transfer.Prog.rep_readType _
                                (fun ρ => Finset ρ.2) _ _ q51 :); have q54 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q38.stage q43 q41) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q43 _ q41 q46 q42 :);
                                have q53 := (@Transfer.Prog.fits q38.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ =>
                                {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2}) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                (QN 506000000)) b) v) q43) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q31 (q38.run i)⟩, q29 (q38.run i)⟩, q39 i⟩, q41 i⟩) q47 q52 :); (Transfer.doneBase q38.stage _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q38.stage Type ℕ) q54 :) :); (Transfer.discharge _ _ Weights _ _ q37 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q57 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Bool) q59 :)
                              have q103 := fun (q71 : ShelfModel.Stage) => have q101 := (fun (q72 : ShelfModel.Sample → Bool) (q73 : Rep q71 b q72) => have q99 := (fun (q74 : ShelfModel.Sample → ℕ) (q75 : Rep q71 (QN 506000000) q74) =>
                                have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q74 (@Transfer.Prog.models_empty q71) q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :);
                                have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q74 i)) (@Transfer.Prog.models_empty q71) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _
                                (fun i => ℤ) q78 (@Transfer.tr_std q71 Type ℤ) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q98 := (fun (q81 : Reidx q71) (q82 : (i : ShelfModel.Sample) → Fin (q74
                                (q81.run i)) → ℤ) (q83 : Rep q81.stage v q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q74 (q81.run i)) (@Transfer.Prog.models_empty q81.stage)
                                (Rep.reidx q75 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ (fun i => q72 (q81.run i)) q86 (Rep.reidx q73 q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
                                Fin ρ.1.2 → ℤ) Weights _ v _ q82 q87 q83 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q81.stage)
                                (@Transfer.tr_std q81.stage Type Bool) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q74 (q81.run i))) q90 (@Transfer.Prog.rep_readType _ _ _ _ _
                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q75 q81))) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :);
                                have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q74 (q81.run i))) (@Transfer.Prog.models_empty q81.stage) q92 :); have q94 := (Transfer.Prog.rep_readType _
                                (fun ρ => Finset ρ.2) _ _ q93 :); have q96 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81.stage (hval i) q84) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                (hval i) _ q84 q88 q85 :); have q95 := (@Transfer.Prog.fits q81.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ =>
                                {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ p.2.val < ρ.2}) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                (QN 506000000)) b) v) (hval i)) Reads (fun i => ⟨⟨⟨⟨PUnit.unit, q74 (q81.run i)⟩, q72 (q81.run i)⟩, q82 i⟩, q84 i⟩) q89 q94 :); (Transfer.doneBase q81.stage _ q95 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q81.stage Type ℕ) q96 :) :); (Transfer.discharge _ _ Weights _ _ q80 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℕ) q99 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type Bool) q101 :)
                              have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q2 i))
                                (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q7 (@Transfer.tr_std q1 Type ℤ) :); have q9 := (Transfer.Prog.rep_readType _
                                (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q115 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)) → ℤ) (q12 : Rep q10.stage v q11) => have q113 := (fun (q13 : Reidx q10.stage)
                                (q14 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q13.run i)))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q10.run (q13.run i)))
                                (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q10) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                Type) q4 _ Bank _ (fun i => Fin (q2 (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q18
                                (@Transfer.tr_std q13.stage Type ℤ) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) _ v _ (fun i => q11 (q13.run i)) q19 (Rep.reidx q12 q13) :);
                                have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ q14 q20 q15 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bank (fixed ℤ) v i) _ q21 :);
                                have q23 := (Transfer.tr_eq _ _ (ieval v i) _ _ _ q22 (@Transfer.tr_std q13.stage ℤ 1) :); have q111 := (fun (q24 : Reidx q13.stage) (q25 : ∀ (i : ShelfModel.Sample), ¬q11 (q13.run (q24.run i)) (q14
                                (q24.run i)) = 1) => have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q2 (q10.run (q13.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
                                (Rep.reidx (Rep.reidx q3 q10) q13) q24) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _
                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q13) q24)) (@Rep.reidx _ _ _ i q14 q15 q24)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                (fixed ℕ) _ (hval i) _ (fun i => (q14 (q24.run i)).val) (@Transfer.Prog.models_empty q24.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q66
                                (@Transfer.tr_std q24.stage ℕ 1) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q67 :); have q109 := (fun (q26 : ShelfModel.Sample → Bool)
                                (q27 : Rep q24.stage b q26) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ b _ q26 q62 q27 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ (fun i => q11
                                (q13.run (q24.run i))) q63 (Rep.reidx (Rep.reidx q12 q13) q24) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q43 _ (fun i => (q14 (q24.run i)).val + 1) q64 q68 :);
                                have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q69 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _
                                (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q64 q65) :); have q105 := (Transfer.tr_eq _ _ (marks b v q43) (marks b v (hval i)) _ _ q70 q104 :); have q107 := (fun (q106 : ShelfModel.Sample) => q0 _ _ _
                                (q25 q106) (q26 q106) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q105 q107) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type Bool) q109 :) :);
                                (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q23) q111 :) :); (Transfer.discharge _ _ (HFin N) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q10))) q113 :) :); (Transfer.discharge _ _ Weights _ _ q9 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q116 :)
                              exact Transfer.doneClose _ _ q118); clear b v i h; intro capture v i h b)) <;>
    ext ⟨u,j⟩ <;> simp <;> by_cases k : j=i
  all_goals first | subst j; simp [h] | try simp [k]
  all_goals omega

namespace Deck
variable {d : Deck E}

/-- Subset and computed run agree. -/
def Melt (d : Deck E) :=
  ∀ b v, Binary v →
    d.run b v plus N ≈ᵣ[nGoal G] d.Y (marks b v N) plus

theorem First.melt (h : d.First) (p : d.Plays) : d.Melt := by
  intro b v binary
  have fold := cool.fold (p.fold b (linear v) plus)
  refine Ray.near_end (f:=d.run b v plus) (g:=fun j => d.Y (marks b v j) plus)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         let q2 : (Hy ℝ) := hnatCast (hcard (HFin N))
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Tropic.Step.one q5
         have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
         let q8 := Q 506000000
         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
         have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
         let q11 := Scale.R.val (Scale.res G q8)
         let q12 := Scale.R.val (Scale.res G q2)
         let q13 := q2 - q12
         let q14 := q8 - q11
         let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q6) fun h => q12)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q2 (hnatCast N))
                                            (Tropic.fork q5 4 (fun h => hnatCast N) fun h => q2))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (hnatCast N) q8) (Tropic.fork q5 7 (fun h => q8) fun h =>
           Tropic.Step.cost q5 q11)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q11) fun h => q14) (Tropic.fork q5 11 (fun h => Q 510000000) fun h => Tropic.Step.cost q5 q8))) }
         have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl)
         have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q11) _ q16
         have q18 := Tropic.spot_intro q5 q15 8 (Tropic.Step.cost q5 q11) 15 rfl rfl
         have q19 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
         have q20 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q19)
         have q25 := Tropic.spot_intro q5 q15 11 (Q 510000000) 15 rfl rfl
         have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ q25 q9 q10 _ (@Tropic.Mag.weak q5 q15 _ _ _ _ q25 q6 _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) (@tall _ qi1)
           (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) (@Tropic.checked q5 q15 _ 15 rfl rfl)
         have q29 := fun (q27 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q27)
         let q30 := Tropic.Step.two q5
         have q31 := Tropic.spot_intro q5 q15 12 (Tropic.Step.cost q5 q8) 15 rfl rfl
         have q32 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
         have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q8) q29 q32
         have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q15 _ q8 _ (@Tropic.spot_intro q5 q15 12 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) _ q33
         have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q16) _ q34
         have q38 := fun (q24 : ¬Tropic.Cmp q5 (Scale.v G) q8 q6) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) q24 q10 _ q35
           (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q36) :)
         have q39 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q38)
         have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q39
         have q42 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
         have q45 := fun (q23 : Tropic.Promo q5 true q8 q14) => have q41 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q29 :); have q43 := (Tropic.Mag.weak _ _ _ q30 _ _
           (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q29 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q15 10 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) q40 q41 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :)
         have q46 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 10 q14 15 rfl rfl) q45
         have q50 := fun (q21 : ¬Tropic.Promo q5 true q8 q11) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 9 q11 15 rfl rfl) q21 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 9))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q8 _ (@Tropic.Lin.radd q5 q15 q14 _
           (@Tropic.spot_intro q5 q15 10 q14 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 9 q11 15 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) (@Tropic.Op.subRow q5 q8 q11))) _ q47 :);
           (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
              (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) q48 0
              (@Tropic.checked q5 q15 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))) :)
         have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
         have q52 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
         have q53 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 9 q11 15 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_link _ q30 _ _ q51 q29) q52
         have q55 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) q2 _
           (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 6 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) _ _
           (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q8)))
         have q58 := Tropic.spot_intro q5 q15 3 (Tropic.Op.sub q5 q2 (hnatCast N)) 15 rfl rfl
         have q59 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
         have q60 := Tropic.spot_intro q5 q15 6 (Tropic.Op.sub q5 (hnatCast N) q8) 15 rfl rfl
         have q61 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q8) (@QN_cast _))
         have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q58 q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q60 q61)
         have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ q58 _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _
           (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ q60 q8 _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q8)))
         have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
         have q69 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q8) (@QN_cast _))
         have q70 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q58 q68) (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q60 q69)
         have q72 := fun (q64 : ¬Tropic.Cmp q5 q30 q8 q2) => have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q65)
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q66 :); (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                           (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5
           (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))) :)
         have q75 := fun (q63 : Tropic.Good q5 true true q2) => have q73 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (HFin N))) q63 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q29 q73 :)
         have q77 := fun (q54 : ¬Tropic.Cmp q5 q30 q2 q8) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) q54 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 15 7))) q56 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q62) 0
                                                         (@Tropic.checked q5 q15 _ 15 rfl rfl) q75 :)
         have q78 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q29
         have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) (Classical.byContradiction q77) q78 q52
         have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q15 _ q30 q8 _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 9 q11 15 rfl rfl) q51 q29 q52) _ q79
         have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q20) _ (Tropic.Mag.plus _ _ _ _ q53 _ q80)
         have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (@Tropic.spot_intro q5 q15 0 q13 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q2 _
           (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ q58 _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) q2 _
           (Tropic.spot_intro q5 q15 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q15 _ _ q60 q8 _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl)
           (@Tropic.Op.subRow q5 _ q8)))
         have q93 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rootMark q5 q11)
         have q94 := Tropic.Mag.ofUnit _ _ q11 _ q16
         have q102 := Tropic.Lin.ofGood _ _ false q12 true _ _ q58 (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
         have q103 := Tropic.Lin.ofGood _ _ false q12 true _ _ q60 (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q8) (@QN_cast _))
         have q104 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q103
         have q110 := fun (q1 : ¬Grow (nGoal G) (Scale.res G q2) 1) => have q84 := (fun (q83 : Tropic.Cmp q5 q11 q12 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q83) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q84 q10 _ (@Tropic.Mag.weak q5 q15 _ _ q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl)
           (@Scale.R.mod G _) (@Tropic.Step.cmp_z q5 q11 q12 q6 q84) (@Tropic.Mag.leftMark q5 _ _ q11 q19)) (@Tropic.checked q5 q15 _ 15 rfl rfl) :); have q87 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
           have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 q2 15 rfl rfl) q3 q10 _ q81 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
           (Tropic.Mag.joinOut _ _ _ _ q82 q85) :) :); have q88 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q87) :); have q89 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q88 :);
           have q98 := (fun (q92 : Tropic.Cmp q5 q30 q12 q8) => have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q15 q11 q30 q11 _ (Tropic.spot_intro q5 q15 9 q11 15 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q11)
           (Tropic.Step.cmp_link _ q30 _ _ q51 q29) (@Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.plus q5 q15 q11 _ (@Tropic.Mag.weak q5 q15 q11 q30 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q8 _
           (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) q92 (@Tropic.Step.cmp_z q5 q11 q12 q6 q84) (@Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.weak q5 q15 q11 q30 q8 _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) q11 _
           (Tropic.spot_intro q5 q15 9 q11 15 rfl rfl) q51 q29 (@Tropic.Mag.twoMark q5 q11))) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q94 _ q93) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q84 q10 _ q96 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :);
           have q99 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 7 q8 15 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q91) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 7))) q99 :); have q107 := (fun (q90 : ¬Tropic.Cmp q5 q30 q12 q13) => have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 0 q13 15 rfl rfl) q90 :); have q105 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.spot (Nat.pow 15 0)) q101 _ q104 :); (Tropic.Lin.finish q5 q15 false q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
           (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q105) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q84) :) :);
           have q108 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q84) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
           (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q89 q108 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.strong q5 q15 _ q11 q6 _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q84 q10) _
           (@Tropic.Mag.weak q5 q15 _ q30 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 0 q13 15 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q5
           (Scale.v G)))) (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :)
         exact Classical.byContradiction q110)) (by exact fun I => Plot.app (Plot.app (Plot.app (legal_run d I) (legal_auto b I)) (legal_auto v I)) (legal_auto plus I)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_Y d J) (Transfer.Prog.plot_read ((_ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) × ℕ) (fun ρ => Finset (Bool × Fin ρ.1.1.1.2)) (fun ρ => {p | p.1 = ρ.1.1.2 ∧ ρ.1.2 p.2 = 1 ∧ ↑p.2 < ρ.2}) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Bool) × (Fin ρ.1.2 → ℤ)) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Bool) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) b) v) J) ‹Plot x›))) (legal_auto plus J)) ?_ ?_
  · rw [marks_zero]
    refine Ray.Near.trans ?_ h.zero.symm
    unfold run; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q2 := on cool (path d b (linear v) plus 0)
                 let q3 := Q 506000000
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 have q8 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                 have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
                 let q10 := Scale.v polish
                 have q11 := Tropic.Step.cmp_link q6 q10 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                 have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                 have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
                 let q14 := Scale.R.val (Scale.res G q3)
                 let q15 := q3 - q14
                 let q16 := Tropic.Step.cost q6 q14
                 let q17 := Tropic.Step.cost q6 q10
                 let q18 := Scale.R.val (Scale.res G q10)
                 have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q20 := Tropic.Op.sub q6 2 q10
                 let q21 := Ray.d2 q2 0
                 let q22 := Scale.R.val q21
                 let q23 := q10 - q18
                 let q24 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16) fun h => q14)) (Tropic.fork q6 5
                                                    (Tropic.fork q6 4 (fun h => Q 510000000) fun h => q3) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q3) fun h => Q 509000000))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8
                   (fun h => Tropic.Step.cost q6 (Q 509000000)) fun h => q17) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q18) fun h => q18)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q10) fun h => q20) (Tropic.fork q6 14
                   (fun h => q22) (Tropic.fork q6 15 (fun h => q23) fun h => 2)))) }
                 have q25 := Tropic.spot_intro q6 q24 4 (Q 510000000) 15 rfl rfl
                 have q26 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3)
                 have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
                 have q28 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q27
                 have q29 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
                 have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ q25 q13 q11 _ q28 q29
                 have q33 := fun (q31 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q3 true q31)
                 let q34 := Tropic.Step.two q6
                 have q35 := Tropic.spot_intro q6 q24 6 (Tropic.Step.cost q6 q3) 15 rfl rfl
                 have q36 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3)
                 have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q3) q33 q36
                 have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ q3 _ (@Tropic.spot_intro q6 q24 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 q26)) _ q37
                 have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl))) _ q38
                 have q41 := Tropic.spot_intro q6 q24 7 (Q 509000000) 15 rfl rfl
                 have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl))) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.marked q6 q24 _ _ _
                   (@Tropic.spot_intro q6 q24 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26))) _ (@Tropic.Mag.weak q6 q24 _ q34 _ _ q41 _ _ (@Tropic.spot_intro q6 q24 8 _ 15 rfl rfl)
                   (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) q36))
                 have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ q41 q9 q11 _ q42 (@Tropic.checked q6 q24 _ 15 rfl rfl)
                 have q45 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) q4 q11 _ q39
                   (@Tropic.checked q6 q24 _ 15 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q40) q43 :); (Tropic.Mag.finish _ _ q44 :)
                 have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q45)
                 have q47 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q46
                 have q49 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q15 _ (@Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) q3 _
                   (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14)))
                 have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 15 q23 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 11 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) (Tropic.Op.subRow q6 q10 q18)
                 have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.rscale q6 q24 _ _ (@Tropic.spot_intro q6 q24 16 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) 1 2
                   (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q24 q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 16 _ 15 rfl rfl)
                   (@Tropic.Op.subRow q6 _ q10)))
                 have q56 := fun (q54 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q54)
                 have q57 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (Classical.byContradiction q56)
                 have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q57 2
                 have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q53) _ q58
                 have q63 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G))
                 have q64 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q63)
                 have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ q25 q13 q11 _ q64 q29
                 have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl)
                 have q68 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q67)
                 have q71 := fun (q69 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
                 have q76 := fun (q66 : Tropic.Cmp q6 q34 q17 q7) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q66 q71 (Tropic.Mag.twoMark q6 q3) :);
                   have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) (@Tropic.checked q6 q24 _ 15 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
                   (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ q41 q9 q11 _ q74
                   (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
                 have q77 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q76) q71
                 have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q77 (@Tropic.Mag.leftMark q6 _ _ _ q63)
                 have q81 := fun (q62 : ¬Tropic.Cmp q6 (Scale.v G) q10 q7) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) q62 q11 _ q78
                   (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q79) :)
                 have q82 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q81)
                 have q83 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q23) (@Iff.refl _) q82
                 have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.rscale q6 q24 _ _ (@Tropic.spot_intro q6 q24 16 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
                   (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 16 _ 15 rfl rfl)
                   (@Tropic.Op.subRow q6 _ q10)))
                 have q90 := fun (q86 : Tropic.Cmp q6 q34 q10 q7) => have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) _ (@Tropic.Mag.plus q6 q24 q3 _ q68 _ (@Tropic.Mag.plus q6 q24 q3 _
                   (@Tropic.Mag.weak q6 q24 q3 q34 q17 _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q6 q3)) _
                   (@Tropic.Mag.weak q6 q24 q3 q34 q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q86 q77 (Tropic.Mag.twoMark q6 q3)))) (@Tropic.checked q6 q24 _ 15 rfl rfl) :);
                   have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ q41 q9 q11 _ q88 (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
                 have q91 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q90
                 have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q91 2
                 have q97 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.rscale q6 q24 _ _ (@Tropic.spot_intro q6 q24 16 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) 1 2
                   (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q24 q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 16 _ 15 rfl rfl)
                   (@Tropic.Op.subRow q6 _ q10)))
                 have q99 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 2 q10) (Scale.two_le (QS 509000000))
                 have q100 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q99
                 have q103 := fun (q96 : ¬Tropic.Promo q6 true q7 q10) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 12))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q100 :);
                   (Tropic.Lin.finish q6 q24 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))
                      (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 1 (@Tropic.checked q6 q24 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
                 have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103)
                 have q106 := fun (q84 : ¬Tropic.Cmp q6 q34 q10 q20) => have q93 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q84 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot
                   (Nat.pow 15 13)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q85) _ q94 :);
                   (Tropic.Lin.finish q6 q24 true q10 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                      (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                      (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot
                      (Nat.pow 15 13)))) q95 0 (@Tropic.checked q6 q24 _ 15 rfl rfl) q104 :)
                 have q107 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77
                 have q109 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q67)
                 have q110 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl)
                 have q111 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q6 (Scale.v G))
                 have q115 := fun (q61 : Tropic.Promo q6 true q20 q23) => have q108 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q107 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q6 q24 _ _
                   (@Tropic.Mag.weak q6 q24 _ q34 q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) (Classical.byContradiction q106) q77 (Tropic.Mag.twoMark q6 (Scale.v G))) _
                   (@Tropic.Mag.weak q6 q24 _ q34 q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q23 _ (Tropic.spot_intro q6 q24 15 q23 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q107 (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
                   have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 15 q23 15 rfl rfl) _ _
                   (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q83 q108 _ q113 (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
                 have q116 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 15 q23 15 rfl rfl) q115
                 have q120 := fun (q118 : Tropic.Good q6 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77 (Tropic.Step.sign_zero _ _ q118 q99)
                 have q122 := fun (q51 : ¬Tropic.Promo q6 true q20 q18) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 11 q18 15 rfl rfl) q51 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 11))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q116 :);
                   (Tropic.Lin.finish q6 q24 true q20 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 16)) 1)
                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 15 16)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))
                      (Tropic.Lin.plus _ _ _ _ _ q59 _ q117) 0 (@Tropic.checked q6 q24 _ 15 rfl rfl) q120 :)
                 have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
                 have q124 := Tropic.spot_intro q6 q24 10 (Tropic.Step.cost q6 q18) 15 rfl rfl
                 have q125 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 q18)
                 have q126 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 11 q18 15 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q6 q18) (Tropic.Step.cmp_link _ q34 _ _ q123 q107) q125
                 have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ q18 _ (@Tropic.spot_intro q6 q24 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _))) _ q126
                 have q128 := Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.weak q6 q24 _ q34 q17 _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl)
                   (Tropic.Step.cost_ub _ _ q76) q71 q125) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.weak q6 q24 _ q34 q10 _ (Tropic.spot_intro q6 q24 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl)
                   (Classical.byContradiction q106) q77 q125) _ (@Tropic.Mag.weak q6 q24 _ q34 q20 _ (Tropic.spot_intro q6 q24 13 q20 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q24 11 q18 15 rfl rfl) q123 q107 q125)))
                 have q129 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 9 q17 15 rfl rfl) _ q128 (@Tropic.checked q6 q24 _ 15 rfl rfl)
                 have q130 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q129
                 have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ q41 q9 q11 _ q130 (@Tropic.checked q6 q24 _ 15 rfl rfl)
                 have q134 := fun (q132 : Tropic.Cmp q6 q18 q7 q22) => Iff.mp (@Iff.refl _) (@Fold.zero G κ C E _ _ _ _ fold) (@Iff.mpr _ _ (@RTrop.grow G _ _ q21) q132)
                 have q139 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q67)
                 have q142 := fun (q140 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q140)
                 have q151 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
                 have q154 := fun (q149 : Tropic.Promo q6 true q3 q15) => have q150 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q149) q33 :); have q152 := (Tropic.Mag.weak _ _ _ q34 _ _
                   (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q149) q33 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q47 q150 _ (Tropic.Mag.plus _ _ _ _ q151 _ q152) (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q153 :)
                 have q155 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) q154
                 have q159 := fun (q147 : ¬Tropic.Promo q6 true q3 q14) => have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) q147 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 3))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q24 _ q3 _ (@Tropic.Lin.radd q6 q24 q15 _
                   (@Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q156 :);
                   (Tropic.Lin.finish q6 q24 true q3 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                      (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q157 0
                      (@Tropic.checked q6 q24 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _))) :)
                 have q160 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159)
                 have q161 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_link _ q34 _ _ q160 q33)
                   (Tropic.Mag.rootMark q6 q34)
                 have q162 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) q160 q33 (Tropic.Mag.rootMark q6 q34)
                 have q164 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q3 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                 have q165 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                 have q167 := fun (q138 : Tropic.Cmp q6 q34 q16 q7) => have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q138 q142
                   (Tropic.Mag.rootMark q6 q34) :); have q144 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q139 _ q143) (@Tropic.checked q6 q24 _ 15 rfl rfl) :);
                   have q145 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q67) _ q145 :);
                   have q163 := (Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.plus _ _ _ _ q161 _ q162) :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _
                   (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) q164 q11 _ q163 q165 :); (Tropic.Mag.finish _ _ q166 :)
                 have q168 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q167) q142 q125
                 have q169 := Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.marked q6 q24 _ q3 _ q35 (@Tropic.Mag.leftMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _)))
                 have q179 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q159)
                 have q185 := fun (q1 : ¬Ray.Near (nGoal G) q2 0) => have q136 := (fun (q135 : ¬Grow (nGoal G) 1 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q135) :); have q137 := (@Iff.mp _ (Tropic.Cmp q6 q14 q7 q22) (@RTrop.grow G
                   (nGoal G) 1 q21) (Classical.byContradiction q136) :); have q175 := (fun (q50 : Tropic.Cmp q6 q34 q14 q3) => have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.weak q6 q24 _ q34 q3 _
                   (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q3) q33 q125) _ (@Tropic.Mag.weak q6 q24 _ q34 q14 _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) q3 _
                   (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) q50 (Tropic.Step.cmp_link _ q34 _ _ q160 q33) q125)) :); have q171 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) _ q170
                   (@Tropic.checked q6 q24 _ 15 rfl rfl) :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 14 q22 15 rfl rfl) q137 q11 q171 :);
                   have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 14 q22 15 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q7 15 rfl rfl) q134 (Tropic.Step.cmp_link _ _ _ _ q137 q11) _ q172
                   (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q173) :) :); have q176 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 5 q3 15 rfl rfl) q175 :);
                   have q181 := (fun (q48 : ¬Tropic.Promo q6 false q14 q15) => have q177 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) q48 :); have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 5))) q176 (Tropic.Pack.spot (Nat.pow 15 0)) q177 :); (Tropic.Lin.finish q6 q24 true q14 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q178) 0 (@Tropic.checked q6 q24 _ 15 rfl rfl) q179 :) :); have q182 := (Tropic.Step.promo_cmp _ _ _ _
                   (Classical.byContradiction q181) :); have q183 := (Tropic.Step.cmp_link _ q34 _ _ q182 (Tropic.Step.cmp_link _ q34 _ _ q160 q33) :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q47 q183 _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.plus q6 q24 _ _ q109 _ (@Tropic.Mag.scaleLB q6 q24 _ q14 _
                   (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl))) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.weak q6 q24 _ q34 q16 _ (Tropic.spot_intro q6 q24 2 q16 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl)
                   (Tropic.Step.cost_ub _ _ q167) q142 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q24 _ q34 q14 _ (Tropic.spot_intro q6 q24 3 q14 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q24 0 q15 15 rfl rfl) q182
                   (Tropic.Step.cmp_link _ q34 _ _ q160 q33) (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :)
                 exact Classical.byContradiction q185)
  · intro i
    refine ⟨_,(fold.step i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 := Q 506000000
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.one q5
                                      have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                                      let q9 := Scale.v polish
                                      have q10 := Tropic.Step.cmp_link q5 q9 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                      have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                      have q12 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q11)
                                      let q13 := Scale.R.val (Scale.res G q2)
                                      let q14 := q2 - q13
                                      let q15 := Tropic.Step.cost q5 q9
                                      let q16 := Scale.R.val (Scale.res G q9)
                                      let q17 := q9 - q16
                                      let q18 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q6) fun h => q13)) (Tropic.fork q5 3 (fun h =>
                                                                         Q 510000000) (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q2))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Q 509000000) (Tropic.fork q5 7 (fun h =>
                                        Tropic.Step.cost q5 (Q 509000000)) fun h => q15)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q16) fun h => q16) (Tropic.fork q5 11 (fun h => q9) fun h => q17))) }
                                      have q19 := Tropic.spot_intro q5 q18 3 (Q 510000000) 9 rfl rfl
                                      have q20 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q2)
                                      have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                      have q22 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) q21
                                      have q23 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) 9 rfl rfl
                                      have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _ q19 q12 q10 _ q22 q23
                                      have q27 := fun (q25 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero q5 q2 true q25)
                                      let q28 := Tropic.Step.two q5
                                      have q29 := Tropic.spot_intro q5 q18 5 (Tropic.Step.cost q5 q2) 9 rfl rfl
                                      have q30 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q2)
                                      have q31 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q18 4 q2 9 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q5 q2) q27 q30
                                      have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ q2 _ (@Tropic.spot_intro q5 q18 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 q20)) _ q31
                                      have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl))) _ q32
                                      have q35 := Tropic.spot_intro q5 q18 6 (Q 509000000) 9 rfl rfl
                                      have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl))) _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.marked q5 q18 _ _ _
                                        (@Tropic.spot_intro q5 q18 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q5 q18 _ q28 _ _ q35 _ _ (@Tropic.spot_intro q5 q18 7 _ 9 rfl rfl)
                                        (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8) q30))
                                      have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _ q35 q8 q10 _ q36 (@Tropic.checked q5 q18 _ 9 rfl rfl)
                                      have q39 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q18 4 q2 9 rfl rfl) q3 q10 _ q33 (@Tropic.checked q5 q18 _ 9 rfl rfl) :); have q38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q34) q37 :);
                                        (Tropic.Mag.finish _ _ q38 :)
                                      have q40 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q39)
                                      have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q40
                                      have q43 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q14 _ (@Tropic.spot_intro q5 q18 0 q14 9 rfl rfl) q13 _ (Tropic.spot_intro q5 q18 2 q13 9 rfl rfl) q2 _
                                        (Tropic.spot_intro q5 q18 4 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
                                      have q49 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                      have q50 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q49)
                                      have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _ q19 q12 q10 _ q50 q23
                                      have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl)
                                      have q54 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q53)
                                      have q57 := fun (q55 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q55)
                                      have q62 := fun (q52 : Tropic.Cmp q5 q28 q15 q6) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q15 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) q52 q57
                                        (Tropic.Mag.twoMark q5 q2) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q15 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q58) (@Tropic.checked q5 q18 _ 9 rfl rfl) :);
                                        have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q59 :);
                                        have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _ q35 q8 q10 _ q60 (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                                      have q63 := Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.cost_ub _ _ q62) q57
                                      have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) (@And.left _ _ (@QS_cmp _)) q63 (@Tropic.Mag.leftMark q5 _ _ _ q49)
                                      have q67 := fun (q48 : ¬Tropic.Cmp q5 (Scale.v G) q9 q6) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl) q48 q10 _ q64 (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q65) :)
                                      have q68 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q67)
                                      have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q68
                                      have q70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q53)
                                      have q71 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q18 8 q15 9 rfl rfl)
                                      have q74 := fun (q47 : Tropic.Cmp q5 q28 q9 q17) => have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ q28 q15 _
                                        (Tropic.spot_intro q5 q18 8 q15 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl) (Tropic.Step.cost_ub _ _ q62) q57 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q18 _ q28 q9 _
                                        (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl) q17 _ (Tropic.spot_intro q5 q18 12 q17 9 rfl rfl) q47 q63 (@Tropic.Mag.twoMark q5 _))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q5 q18 12 q17 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) q69 (Tropic.Step.cmp_link _ _ _ _ q47 q63) _ q72 (@Tropic.checked q5 q18 _ 9 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q73 :)
                                      have q75 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 12 q17 9 rfl rfl) q74
                                      have q79 := fun (q45 : ¬Tropic.Cmp q5 q28 q9 q16) => have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 10 q16 9 rfl rfl) q45 :); have q76 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q9 _
                                        (@Tropic.Lin.radd q5 q18 q17 _ (@Tropic.spot_intro q5 q18 12 q17 9 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 10 q16 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl)
                                        (@Tropic.Op.subRow q5 q9 q16))) _ q76 :); (Tropic.Lin.finish q5 q18 false q9 true (Tropic.Pack.spot (Nat.pow 9 11)) (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 11))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))))) q77 0
                                                                                     (@Tropic.checked q5 q18 _ 9 rfl rfl) q63 :)
                                      have q80 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q63
                                      have q81 := Tropic.spot_intro q5 q18 9 (Tropic.Step.cost q5 q16) 9 rfl rfl
                                      have q82 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 q16)
                                      have q83 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q18 10 q16 9 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q5 q16) q80 q82
                                      have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ q16 _ (@Tropic.spot_intro q5 q18 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 q16 (@Tropic.Mag.rootMark q5 _))) _ q83
                                      have q85 := Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ q28 q15 _ (Tropic.spot_intro q5 q18 8 q15 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl)
                                        (Tropic.Step.cost_ub _ _ q62) q57 q82) _ (@Tropic.Mag.weak q5 q18 _ q28 q9 _ (Tropic.spot_intro q5 q18 11 q9 9 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 10 q16 9 rfl rfl)
                                        (Classical.byContradiction q79) q63 q82))
                                      have q86 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 8 q15 9 rfl rfl) _ q85 (@Tropic.checked q5 q18 _ 9 rfl rfl)
                                      have q87 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q86
                                      have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _ q35 q8 q10 _ q87 (@Tropic.checked q5 q18 _ 9 rfl rfl)
                                      have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q53) _ (@Tropic.Mag.marked q5 q18 _ q2 _ q29 (@Tropic.Mag.leftMark q5 _ q2 q16 (@Tropic.Mag.rootMark q5 _)))
                                      have q104 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 2)))))) 9 rfl rfl
                                      have q106 := fun (q1 : ¬Grow (peak G) (nGoal G) 1) => have q90 := (fun (q89 : Tropic.Cmp q5 q16 q13 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q89) :); have q95 := (fun
                                        (q44 : Tropic.Cmp q5 q28 q13 q2) => have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ q28 q2 _ (Tropic.spot_intro q5 q18 4 q2 9 rfl rfl) _ _ q29
                                        (Tropic.Step.cost_lb q5 q2) q27 q82) _ (@Tropic.Mag.weak q5 q18 _ q28 q13 _ (Tropic.spot_intro q5 q18 2 q13 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 4 q2 9 rfl rfl) q44
                                        (@Tropic.Step.cmp_z q5 q16 q13 q6 q90) q82)) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q13 9 rfl rfl) q90 q10 _ q92
                                        (@Tropic.checked q5 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q93) :) :); have q96 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                        (Tropic.spot_intro q5 q18 4 q2 9 rfl rfl) q95 :); have q100 := (fun (q42 : ¬Tropic.Cmp q5 q28 q13 q14) => have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q5 q18 0 q14 9 rfl rfl) q42 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q96 (Tropic.Pack.spot (Nat.pow 9 0)) q97 :);
                                        (Tropic.Lin.finish q5 q18 false q13 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q18 2 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))
                                        (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q98) 0 (@Tropic.checked q5 q18 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q90) :) :); have q101 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q100) (Tropic.Step.cmp_z _ _ _ _ q90) :); have q102 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q18 2 q13 9 rfl rfl) q90 q10 :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q14 9 rfl rfl)
                                        (Classical.byContradiction q100) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q14 9 rfl rfl) _ _
                                        (Tropic.spot_intro q5 q18 1 q6 9 rfl rfl) q41 q101 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) q104 :); (Tropic.Mag.finish _ _ q105 :)
                                      exact Classical.byContradiction q106)),?_⟩
    rw [marks_step]
    rcases binary i with k|k
    · simp [atom,k,a_zero]; rfl
    · simp only [atom,linear_apply,k,a_one,if_true]
      exact h.add _ _ (by simp [marks_mem])

omit [Deep G] in
theorem opposite_distance {F : Bay E (peak G)} {X Y X' Y'}
    (x : F.Beam X X') (y : F.Beam Y Y') :
    X'.d2 Y' =ₐ[peak G] X.d2 Y := by
  rw [Ray.d2_formula,Ray.d2_formula]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 2 * Ray.pair X' Y'
   let q4 := Ray.energy X' + Ray.energy Y' - q3
   let q5 := Ray.energy X + Ray.energy Y
   let q6 := 2 * Ray.pair X Y
   let q7 := q5 - q6
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
   let q11 := Tropic.Step.two q10
   let q12 := q4 - q7
   let q13 := Ray.pair X' Y + Ray.pair X' Y'
   let q14 := q13 - 0
   have q15 := Tropic.Op.scaleMul q10 2 (Ray.pair X' Y') q3 1 2 rfl (Tropic.Op.castRow q10 2)
   let q16 := Tropic.Step.one q10
   let q17 := Ray.energy X - Ray.energy X'
   let q18 := Ray.pair Y X + Ray.pair Y X'
   let q19 := q18 - 0
   let q20 := Tropic.Step.zero q10
   let q21 := Tropic.Op.sub q10 (Ray.pair Y X) (Ray.pair X Y)
   let q22 := Tropic.Op.sub q10 (Ray.pair Y X') (Ray.pair X' Y)
   let q23 : (Tropic.Basis q10) := { base := 75, env := Tropic.fork q10 12 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q14) (Tropic.fork q10 1 (fun h => q16) fun h => q12)) (Tropic.fork q10 3 (fun h => Ray.energy X')
                                       (Tropic.fork q10 4 (fun h => Ray.energy Y') fun h => Ray.energy X' + Ray.energy Y'))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => q3) (Tropic.fork q10 7 (fun h => Ray.pair X' Y') fun h => q4))
                                       (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Ray.energy X) fun h => Ray.energy Y) (Tropic.fork q10 11 (fun h => q5) fun h => q6)))) (Tropic.fork q10 18 (Tropic.fork q10 15 (Tropic.fork q10 13
     (fun h => Ray.pair X Y) (Tropic.fork q10 14 (fun h => q7) fun h => q17)) (Tropic.fork q10 16 (fun h => Ray.energy Y - Ray.energy Y') (Tropic.fork q10 17 (fun h => Ray.pair Y X) fun h => Ray.pair Y X'))) (Tropic.fork q10 21
     (Tropic.fork q10 19 (fun h => q18) (Tropic.fork q10 20 (fun h => q19) fun h => q20)) (Tropic.fork q10 23 (Tropic.fork q10 22 (fun h => Ray.pair X' Y) fun h => q13) (Tropic.fork q10 24 (fun h => q21) fun h => q22)))) }
   have q24 := Tropic.spot_intro q10 q23 7 (Ray.pair X' Y') 75 rfl rfl
   have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q23 6 q3 75 rfl rfl) _ _ q24 _ _ q15
   have q26 := Tropic.spot_intro q10 q23 5 (Ray.energy X' + Ray.energy Y') 75 rfl rfl
   have q27 := Tropic.Op.subRow q10 (Ray.energy X' + Ray.energy Y') q3
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q23 8 q4 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 6 q3 75 rfl rfl) _ _ q26 q27
   have q29 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzNeg _ _ _ q28)
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 3 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 4 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 5 _ 75 rfl rfl) rfl) _ q29
   have q31 := Tropic.spot_intro q10 q23 9 (Ray.energy X) 75 rfl rfl
   have q32 := Tropic.spot_intro q10 q23 10 (Ray.energy Y) 75 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ (Tropic.spot_intro q10 q23 11 q5 75 rfl rfl) (@Eq.refl (Scale.R G) q5)
   have q34 := Tropic.Lin.rzNeg q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot (Nat.pow 75 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))) q33
   have q35 := Tropic.spot_intro q10 q23 13 (Ray.pair X Y) 75 rfl rfl
   have q36 := Tropic.Op.scaleMul q10 2 (Ray.pair X Y) q6 1 2 rfl (Tropic.Op.castRow q10 2)
   have q37 := Tropic.Lin.rscale q10 q23 q6 (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.spot_intro q10 q23 12 q6 75 rfl rfl) (Ray.pair X Y) (Tropic.Pack.spot (Nat.pow 75 13)) q35 1 2 q36
   have q38 := Tropic.Lin.rzNeg q10 q23 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 13)) 2))) q37
   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q23 14 q7 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 12 q6 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 11 q5 75 rfl rfl) (Tropic.Op.subRow q10 q5 q6)
   have q40 := Tropic.Lin.rzPlus _ _ _ q39 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q12 _ (@Tropic.spot_intro q10 q23 2 q12 75 rfl rfl) q7 _ (Tropic.spot_intro q10 q23 14 q7 75 rfl rfl) q4 _
     (Tropic.spot_intro q10 q23 8 q4 75 rfl rfl) (@Tropic.Op.subRow q10 q4 q7)))
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q38) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q17 _ (@Tropic.spot_intro q10 q23 15 q17 75 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 3 _ 75 rfl rfl) _ _ q31 (@Tropic.Op.subRow q10 _ _))) _
     (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 16 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 4 _ 75 rfl rfl) _ _ q32 (@Tropic.Op.subRow q10 _ _)))
   have q43 := Tropic.spot_intro q10 q23 17 (Ray.pair Y X) 75 rfl rfl
   have q44 := Tropic.spot_intro q10 q23 18 (Ray.pair Y X') 75 rfl rfl
   have q45 := Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ (Tropic.spot_intro q10 q23 19 q18 75 rfl rfl) (@Eq.refl (Scale.R G) q18)
   have q46 := Tropic.Lin.rzNeg q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19)))) q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q46 2) _ (@Tropic.Lin.rzTimes q10 q23 _ (@Tropic.Lin.radd q10 q23 q19 _ (@Tropic.spot_intro q10 q23 20 q19 75 rfl rfl) q20 _
     (@Tropic.spot_intro q10 q23 21 q20 75 rfl rfl) q18 _ (Tropic.spot_intro q10 q23 19 q18 75 rfl rfl) (@Tropic.Op.subRow q10 q18 q20)) 2)
   have q48 := Tropic.Lin.radd q10 q23 q14 (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.spot_intro q10 q23 0 q14 75 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.spot_intro q10 q23 21 q20 75 rfl rfl) q13 (Tropic.Pack.spot
     (Nat.pow 75 23)) (Tropic.spot_intro q10 q23 23 q13 75 rfl rfl) (Tropic.Op.subRow q10 q13 q20)
   have q49 := Tropic.Lin.rzNeg q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23)))) q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 22 _ 75 rfl rfl) _ _ q24 q13 _ (@Tropic.spot_intro q10 q23 23 q13 75 rfl rfl) rfl) 2) _
     (Tropic.Lin.rzTimes _ _ _ q49 2)
   have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q21 _ (@Tropic.spot_intro q10 q23 24 q21 75 rfl rfl) _ _ q35 _ _ q43 (@Tropic.Op.subRow q10 _ _))) 2
   have q52 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q22 _ (@Tropic.spot_intro q10 q23 25 q22 75 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 22 _ 75 rfl rfl) _ _ q44 (@Tropic.Op.subRow q10 _ _))) 2
   have q53 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q47) _ q53
   have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q41) _ q54
   have q59 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.res G (Scale.v polish)) q16 q14) (@Iff.refl _) (Bay.Beam.splits y (Bay.Beam.snd x))
   have q61 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.res G (Scale.v polish)) q16 q17) (@Iff.refl _) (Ray.Opp.energy (Bay.Beam.opp x))
   have q62 := Tropic.Mag.rootMark q10 (Scale.res G (Scale.v polish))
   have q64 := Tropic.Mag.twoMark q10 (Scale.res G (Scale.v polish))
   have q66 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))))) 75 rfl rfl
   have q70 := Tropic.spot_intro q10 q23 16 (Ray.energy Y - Ray.energy Y') 75 rfl rfl
   have q76 := Tropic.Lin.ofZero _ _ false q12 _ q55
   have q85 := Tropic.Op.eqSub q10 (Ray.pair Y X) (Ray.pair X Y)
   have q86 := @Iff.mp _ (Tropic.Good q10 false false q21) q85 (@Ray.pair_comm G κ C E Y X)
   have q87 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q10 q23 24 q21 75 rfl rfl) q86
   have q88 := Tropic.Lin.times q10 q23 false q12 (Tropic.Pack.spot (Nat.pow 75 24)) q87 2
   have q89 := Tropic.Op.eqSub q10 (Ray.pair Y X') (Ray.pair X' Y)
   have q90 := @Iff.mp _ (Tropic.Good q10 false false q22) q89 (@Ray.pair_comm G κ C E Y X')
   have q91 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q10 q23 25 q22 75 rfl rfl) q90
   have q92 := Tropic.Lin.times q10 q23 false q12 (Tropic.Pack.spot (Nat.pow 75 25)) q91 2
   have q99 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))))) 75 rfl rfl
   have q101 := fun (q1 : ¬AlmostEq (peak G) q4 q7) => have q58 := (fun (q57 : ¬Tropic.Cmp q10 (Scale.res G (Scale.v polish)) q16 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q57) :); have q60 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q59) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 1 q16 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 2 q12 75 rfl rfl) (Classical.byContradiction q58)
     (Tropic.Step.cmp_z _ _ _ _ q59) q62 :); have q68 := (fun (q56 : Tropic.Cmp q10 q11 q12 q17) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 2 q12 75 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 15 q17 75 rfl rfl) q56 q60 q64 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 15 q17 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q16 75 rfl rfl) q61
     (Tropic.Step.cmp_link _ _ _ _ q56 q60) _ (Tropic.Mag.plus _ _ _ _ q63 _ q65) q66 :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall q10 q23 false q12 false q17 (Tropic.Pack.spot (Nat.pow 75 15))
     (Tropic.spot_intro q10 q23 15 q17 75 rfl rfl) q68 :); have q73 := (fun (q71 : Tropic.Cmp q10 q11 q12 (Ray.energy Y - Ray.energy Y')) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q10 q23 1 q16 75 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Ray.Opp.energy G κ C E _ Y Y' (@Bay.Beam.opp G κ C E _ Y Y' F y))) (Tropic.Step.cmp_link _ _ _ _ q71 q60) _ (@Tropic.Mag.plus q10 q23 _ _ q63 _ (@Tropic.Mag.weak q10 q23 _ q11 q12 _
     (Tropic.spot_intro q10 q23 2 q12 75 rfl rfl) _ _ q70 q71 q60 q64)) (@Tropic.checked q10 q23 _ 75 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall q10 q23 false q12 false (Ray.energy Y - Ray.energy Y')
     (Tropic.Pack.spot (Nat.pow 75 16)) q70 q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 15)) q69 (Tropic.Pack.spot (Nat.pow 75 16)) q74 :); have q79 := (fun (q77 : Tropic.Cmp q10 q11 q12 q19) =>
     have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 20 q19 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q16 75 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Bay.Beam.splits G κ C E _ F X X' x Y
     (@Bay.Beam.fst G κ C E _ F Y Y' y))) (Tropic.Step.cmp_link _ _ _ _ q77 q60) _ (@Tropic.Mag.plus q10 q23 _ _ q63 _ (@Tropic.Mag.weak q10 q23 _ q11 q12 _ (Tropic.spot_intro q10 q23 2 q12 75 rfl rfl) q19 _
     (Tropic.spot_intro q10 q23 20 q19 75 rfl rfl) q77 q60 q64)) (@Tropic.checked q10 q23 _ 75 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall q10 q23 false q12 true q19 (Tropic.Pack.spot (Nat.pow 75 20))
     (Tropic.spot_intro q10 q23 20 q19 75 rfl rfl) q79 :); have q81 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20))) q80 2 :); have q96 := (fun (q8 : ¬Tropic.Cmp q10 q11 q12 q14) =>
     have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q23 0 q14 75 rfl rfl) q8 :); have q83 := (Tropic.Lin.times q10 q23 false q12 (Tropic.Pack.spot (Nat.pow 75 0)) q82 2 :);
     have q84 := (Tropic.Lin.plus q10 q23 false q12 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20))) 2) q81 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 0)) 2) q83 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q84 _
     (Tropic.Lin.plus _ _ _ _ _ q88 _ q92) :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q75) _ q93 :); (Tropic.Lin.finish q10 q23 false q12 true (Tropic.Pack.spot (Nat.pow 75 2))
     (@Tropic.spot_intro q10 _ 2 q12 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot
     (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 75 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot (Nat.pow 75 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 13)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14))
     (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2)) (Tropic.Pack.spot (Nat.pow 75 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19))))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.spot (Nat.pow 75 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 24)) (Tropic.Pack.spot (Nat.pow 75 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 75 25)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 16))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 75 24)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 25)) 2)))) q94 0 (@Tropic.checked q10 q23 _ 75 rfl rfl) q60 :) :); have q97 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) q60 :);
     have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 2 q12 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 0 q14 75 rfl rfl) (Classical.byContradiction q96) q60 q64 :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 0 q14 75 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q16 75 rfl rfl) q59 q97 _ (Tropic.Mag.plus _ _ _ _ q63 _ q98) q99 :); (Tropic.Mag.finish _ _ q100 :)
   exact Classical.byContradiction q101)

theorem Melt.eq (m : d.Melt) (b v s) (k : Binary v) :
    d.run b v s N ≈ᵣ[nGoal G] d.Y (marks b v N) s := by
  rcases signs s with rfl|rfl
  · exact m b v k
  · have e := opposite_distance (d.run_beam b v plus N)
      (d.Y_beam (marks b v N) plus)
    rw [rev_plus] at e; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         let q2 := Q 506000000
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Tropic.Step.one q5
                         have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                         have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                         let q9 := Scale.v polish
                         have q10 := Tropic.Step.cmp_link q5 q9 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                         have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                         have q12 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q11)
                         let q13 := Scale.R.val (Scale.res G q2)
                         let q14 := q2 - q13
                         let q15 := Tropic.Step.cost q5 q13
                         let q16 := Tropic.Step.cost q5 q9
                         let q17 := Scale.R.val (Scale.res G q9)
                         have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q19 := Tropic.Op.sub q5 2 q9
                         let q20 := Ray.d2 (run d b v minus N) (Y d (marks b v N) minus)
                         let q21 := Scale.R.val q20
                         let q22 := Scale.R.val (Ray.d2 (run d b v plus N) (Y d (marks b v N) plus))
                         let q23 := q21 - q22
                         let q24 := q9 - q17
                         let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q22
                         let q26 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q6) (Tropic.fork q5 2 (fun h => q15) (Tropic.fork q5 3 (fun h =>
                                                            q13) fun h => Q 510000000))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Step.cost q5 q2) (Tropic.fork q5 7 (fun h => Q 509000000) (Tropic.fork q5 8 (fun h =>
                                                            Tropic.Step.cost q5 (Q 509000000)) fun h => q16)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q17) fun h => q17) (Tropic.fork q5 12
                           (fun h => q9) (Tropic.fork q5 13 (fun h => q19) fun h => q23))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => q21) (Tropic.fork q5 16 (fun h => q24) fun h => 2)) (Tropic.fork q5 18 (fun h => q22)
                           (Tropic.fork q5 19 (fun h => q25) fun h => Tropic.Step.zero q5)))) }
                         have q27 := Tropic.spot_intro q5 q26 4 (Q 510000000) 15 rfl rfl
                         have q28 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q2)
                         have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                         have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) q29
                         have q31 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
                         have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q27 q12 q10 _ q30 q31
                         have q35 := fun (q33 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))
                           (Tropic.Step.of_zero q5 q2 true q33)
                         let q36 := Tropic.Step.two q5
                         have q37 := Tropic.spot_intro q5 q26 6 (Tropic.Step.cost q5 q2) 15 rfl rfl
                         have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q2)
                         have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q5 q2) q35 q38
                         have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q26 _ q2 _ (@Tropic.spot_intro q5 q26 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 q28)) _ q39
                         have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q26 _ _ (@Tropic.Mag.ofOne q5 q26 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl))) _ q40
                         have q43 := Tropic.spot_intro q5 q26 7 (Q 509000000) 15 rfl rfl
                         have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q26 _ _ (@Tropic.Mag.ofOne q5 q26 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.marked q5 q26 _ _ _
                           (@Tropic.spot_intro q5 q26 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.weak q5 q26 _ q36 _ _ q43 _ _ (@Tropic.spot_intro q5 q26 8 _ 15 rfl rfl)
                           (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8) q38))
                         have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q44 (@Tropic.checked q5 q26 _ 15 rfl rfl)
                         have q47 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q3 q10 _ q41
                           (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
                         have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q47)
                         have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q48
                         have q51 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q14 _ (@Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q2 _
                           (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
                         have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Op.subRow q5 q9 q17)
                         have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) 1 2
                           (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q26 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q5 _ q9)))
                         have q58 := fun (q56 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
                         have q59 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (Classical.byContradiction q58)
                         have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q59 2
                         have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q55) _ q60
                         have q65 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                         have q66 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q65)
                         have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q27 q12 q10 _ q66 q31
                         have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl)
                         have q70 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q69)
                         have q73 := fun (q71 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
                         have q78 := fun (q68 : Tropic.Cmp q5 q36 q16 q6) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q68 q73
                           (Tropic.Mag.twoMark q5 q2) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) (@Tropic.checked q5 q26 _ 15 rfl rfl) :);
                           have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q76 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
                         have q79 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q78) q73
                         have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q79 (@Tropic.Mag.leftMark q5 _ _ _ q65)
                         have q83 := fun (q64 : ¬Tropic.Cmp q5 (Scale.v G) q9 q6) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q64 q10 _ q80
                           (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q81) :)
                         have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q83)
                         have q85 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q24) (@Iff.refl _) q84
                         have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) 1 2
                           (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _
                           (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
                         have q92 := fun (q88 : Tropic.Cmp q5 q36 q9 q6) => have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ (@Tropic.Mag.plus q5 q26 q2 _ q70 _ (@Tropic.Mag.plus q5 q26 q2 _
                           (@Tropic.Mag.weak q5 q26 q2 q36 q16 _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q5 q2)) _
                           (@Tropic.Mag.weak q5 q26 q2 q36 q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q88 q79 (Tropic.Mag.twoMark q5 q2)))) (@Tropic.checked q5 q26 _ 15 rfl rfl) :);
                           have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q90 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
                         have q93 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q92
                         have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q93 2
                         have q99 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) 1 2
                           (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q26 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q5 _ q9)))
                         have q101 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (QS 509000000))
                         have q102 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q101
                         have q105 := fun (q98 : ¬Tropic.Promo q5 true q6 q9) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 12))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q102 :);
                           (Tropic.Lin.finish q5 q26 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))
                              (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 1 (@Tropic.checked q5 q26 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                         have q106 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105)
                         have q108 := fun (q86 : ¬Tropic.Cmp q5 q36 q9 q19) => have q95 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q86 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94
                           (Tropic.Pack.spot (Nat.pow 15 13)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q87) _ q96 :);
                           (Tropic.Lin.finish q5 q26 true q9 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                              (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot
                              (Nat.pow 15 13)))) q97 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q106 :)
                         have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79
                         have q111 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
                         have q112 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl)
                         have q113 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q5 (Scale.v G))
                         have q117 := fun (q63 : Tropic.Promo q5 true q19 q24) => have q110 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q109 :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _
                           (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) (Classical.byContradiction q108) q79
                           (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q26 _ q36 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q24 _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q63) q109
                           (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q85 q110 _ q115 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :)
                         have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) q117
                         have q122 := fun (q120 : Tropic.Good q5 true false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79 (Tropic.Step.sign_zero _ _ q120 q101)
                         have q124 := fun (q53 : ¬Tropic.Promo q5 true q19 q17) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) q53 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 11))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q118 :);
                           (Tropic.Lin.finish q5 q26 true q19 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q119) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q122 :)
                         have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                         have q126 := Tropic.spot_intro q5 q26 10 (Tropic.Step.cost q5 q17) 15 rfl rfl
                         have q127 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 q17)
                         have q128 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) _ _ q126 (Tropic.Step.cost_lb q5 q17) (Tropic.Step.cmp_link _ q36 _ _ q125 q109) q127
                         have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q26 _ q17 _ (@Tropic.spot_intro q5 q26 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 q17 (@Tropic.Mag.rootMark q5 _))) _ q128
                         have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q16 _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl)
                           (Tropic.Step.cost_ub _ _ q78) q73 q127) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl)
                           (Classical.byContradiction q108) q79 q127) _ (@Tropic.Mag.weak q5 q26 _ q36 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q17 _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) q125 q109 q127)))
                         have q131 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ q130 (@Tropic.checked q5 q26 _ 15 rfl rfl)
                         have q132 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q131
                         have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q132 (@Tropic.checked q5 q26 _ 15 rfl rfl)
                         have q136 := fun (q134 : Tropic.Cmp q5 q17 q6 q23) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q134)
                         have q138 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) (Tropic.Op.subRow q5 q21 q22)
                         have q139 := Tropic.Lin.rzPlus _ _ _ q138 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q25 _ (@Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _
                           (@Tropic.spot_intro q5 q26 20 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q22)))
                         have q140 := Tropic.spot_intro q5 q26 20 (Tropic.Step.zero q5) 15 rfl rfl
                         have q141 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                         have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q140 q141)
                         have q147 := fun (q145 : Tropic.Cmp q5 q13 q6 q22) => Iff.mp (@Iff.refl _) (m b _ k) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q145)
                         have q149 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                         have q167 := @Ray.d2_nonneg G κ C E (run d b v minus N) (Y d (marks b v N) minus)
                         have q168 := @Iff.mp _ (Tropic.Good q5 true false q21) (@RTrop.le G 0 q20) q167
                         have q176 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q69)
                         have q179 := fun (q177 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q177)
                         have q188 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                         have q191 := fun (q186 : Tropic.Promo q5 true q2 q14) => have q187 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q186) q35 :); have q189 := (Tropic.Mag.weak _ _ _ q36 _ _
                           (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q186) q35 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                           have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q49 q187 _ (Tropic.Mag.plus _ _ _ _ q188 _ q189)
                           (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q190 :)
                         have q192 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q191
                         have q196 := fun (q184 : ¬Tropic.Promo q5 true q2 q13) => have q185 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q184 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 3))) q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ q2 _ (@Tropic.Lin.radd q5 q26 q14 _
                           (@Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q193 :);
                           (Tropic.Lin.finish q5 q26 true q2 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                              (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 15 0))))) q194 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))) :)
                         have q197 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q196)
                         have q198 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_link _ q36 _ _ q197 q35)
                           (Tropic.Mag.rootMark q5 q36)
                         have q199 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q197 q35 (Tropic.Mag.rootMark q5 q36)
                         have q201 := @Iff.mp _ (¬Tropic.Cmp q5 q36 q2 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q202 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                         have q204 := fun (q175 : Tropic.Cmp q5 q36 q15 q6) => have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q175 q179
                           (Tropic.Mag.rootMark q5 q36) :); have q181 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q176 _ q180) (@Tropic.checked q5 q26 _ 15 rfl rfl) :);
                           have q182 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) q181 :); have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q69) _ q182 :);
                           have q200 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.plus _ _ _ _ q198 _ q199) :); have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _
                           (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q201 q10 _ q200 q202 :); (Tropic.Mag.finish _ _ q203 :)
                         have q205 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q204) q179 q127
                         have q206 := Tropic.Mag.plus _ _ _ _ q205 _ (@Tropic.Mag.marked q5 q26 _ q2 _ q37 (@Tropic.Mag.leftMark q5 _ q2 q17 (@Tropic.Mag.rootMark q5 _)))
                         have q217 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q196)
                         have q223 := fun (q1 : ¬Ray.Near (nGoal G) (run d b v minus N) (Y d (marks b v N) minus)) => have q156 := (fun (q155 : ¬Grow (nGoal G) 1 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q155) :); have q157 := (@Iff.mp _
                           (Tropic.Cmp q5 q13 q6 q21) (@RTrop.grow G (nGoal G) 1 q20) (Classical.byContradiction q156) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _
                           (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q157 q10 (Tropic.Mag.rootMark q5 q13) :); have q163 := (fun (q144 : Tropic.Promo q5 false q21 q25) => have q154 := (fun (q148 : ¬Tropic.Cmp q5 q36 q25 q22) =>
                           have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) q148 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 20))
                           (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q140 q149) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ q25 _
                           (@Tropic.Lin.radd q5 q26 q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _ q140 (@Tropic.Op.subRow q5 _ q22))) _ q151 :);
                           (Tropic.Lin.finish q5 q26 true q25 false (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19))
                           (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q152 0
                           (@Tropic.checked q5 q26 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q144) :) :); have q158 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q144) (Tropic.Step.cmp_link _ _ _ _ q157 q10) :);
                           have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q158 :); have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.plus q5 q26 q13 _ (@Tropic.Mag.weak q5 q26 q13 q36 q21 _
                           (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q144) (Tropic.Step.cmp_link _ _ _ _ q157 q10) (@Tropic.Mag.twoMark q5 q13)) _
                           (@Tropic.Mag.weak q5 q26 q13 q36 q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) (Classical.byContradiction q154) q158 (@Tropic.Mag.twoMark q5 q13))) :);
                           have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q147 q159 _ q161 (@Tropic.checked q5 q26 _ 15 rfl rfl) :);
                           (Tropic.Mag.finish _ _ q162 :) :); have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q163 :); have q170 := (fun (q166 : Tropic.Good q5 true true q21) =>
                           Tropic.Step.cmp_link _ _ _ _ q157 q10 (Tropic.Step.sign_zero _ _ q168 q166) :); have q172 := (fun (q137 : ¬Tropic.Promo q5 true q21 q23) => have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q137 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q143 (Tropic.Pack.spot (Nat.pow 15 19)) q164 :);
                           (Tropic.Lin.finish q5 q26 true q21 true (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q165) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q170 :) :); have q173 := (Tropic.Step.promo_cmp _ _ _ _
                           (Classical.byContradiction q172) :); have q174 := (Tropic.Step.cmp_link _ q36 _ _ q173 (Tropic.Step.cmp_link _ _ _ _ q157 q10) :); have q213 := (fun (q52 : Tropic.Cmp q5 q36 q13 q2) =>
                           have q207 := (Tropic.Mag.plus _ _ _ _ q206 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q2 _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q5 q2) q35 q127) _
                           (@Tropic.Mag.weak q5 q26 _ q36 q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q52 (Tropic.Step.cmp_link _ q36 _ _ q197 q35) q127)) :);
                           have q208 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ q207 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q157 q10 q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ q209 _ (@Tropic.Mag.weak q5 q26 _ q36 q21 _
                           (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q23 _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q173 (Tropic.Step.cmp_link _ _ _ _ q157 q10) q127) :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q136 q174 _ q210 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
                           (Tropic.Mag.joinOut _ _ _ _ q133 q211) :) :); have q214 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q213 :); have q219 := (fun (q50 : ¬Tropic.Promo q5 false q13 q14) =>
                           have q215 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q50 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q214 (Tropic.Pack.spot
                           (Nat.pow 15 0)) q215 :); (Tropic.Lin.finish q5 q26 true q13 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                           (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q216) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q217 :) :); have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219) :);
                           have q221 := (Tropic.Step.cmp_link _ q36 _ _ q220 (Tropic.Step.cmp_link _ q36 _ _ q197 q35) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                           (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q49 q221 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.plus q5 q26 _ _ q111 _ (@Tropic.Mag.scaleLB q5 q26 _ q13 _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl))) _
                           (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q15 _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q204) q179
                           (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q26 _ q36 q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q220
                           (Tropic.Step.cmp_link _ q36 _ _ q197 q35) (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q222 :)
                         exact Classical.byContradiction q223)

theorem First.mean (h : d.First) (p : d.Plays) (b s) :
    d.M b s ≈ᵣ[jGoal G] 0 := by
  have plusM : d.M b plus ≈ᵣ[jGoal G] 0 := by
    refine Ray.Near.trans ?_ (h.short (marks b ones N))
    rw [M,mul_on]; change pool.on (d.run b ones plus N) ≈ᵣ[_] _
    rw [Ray.Near, Gain.d2]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Ray.d2 (run d b ones plus N) (Y d (marks b ones N) plus)
     let q3 := cash pool G ^ 2 * q2
     have q4 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Q 506000000
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 509000000) q8) (@Iff.refl _) (Q_gap q4)
     have q10 := Tropic.Step.cmp_link q6 (Scale.v polish) (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q11 := Q 505000000
     let q12 := Scale.R.val (Scale.res G q11)
     let q13 := Tropic.Step.cost q6 q12
     let q14 := Scale.R.val (Scale.res G q7)
     let q15 := Tropic.Step.cost q6 q14
     let q16 := Scale.R.val q2
     let q17 := pool.val
     let q18 := Scale.R.val (Scale.res G q17)
     let q19 := Scale.R.val (cash pool G) ^ 2
     let q20 := Scale.R.val (cash pool G ^ 2) * q16
     let q21 := Tropic.Op.mul q6 q17 q7
     let q22 := q11 - q12
     let q23 := q7 - q14
     let q24 := q17 - q18
     let q25 := Tropic.Step.cost q6 (Scale.v polish)
     have q26 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 2 (Tropic.Step.cost q6 q11) 37 rfl rfl
     let q27 := Tropic.Step.two q6
     let q28 := Tropic.Mag.join q6 q27 q11
     let q29 := Tropic.Mag.join q6 q28 q14
     have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q29)
     have q31 := Tropic.Mag.marked _ _ _ _ _ q26 (Tropic.Mag.rightMark _ _ _ _ q30)
     let q33 := Tropic.Step.zero q6
     have q35 := fun (q32 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q33 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q32)
     have q36 := Tropic.Mag.weak _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 3 q11 37 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q6 q11) q35 (Tropic.Mag.leftMark _ _ _ _ q30)
     have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 4 q8 37 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q31 _ q36)
     have q38 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 4 q8 37 rfl rfl
     have q39 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 3 q11 37 rfl rfl
     have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q11 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q41 := Tropic.checked q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h =>
                                        q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18) fun h => q19))))
                                        (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 15
       (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24) (Tropic.fork q6 21
       (fun h => q25) fun h => Scale.v polish)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
     have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q40 q10 _ q37 q41
     let q45 := Tropic.Mag.join q6 q11 q7
     let q46 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q45 (Q 509000000)) (Scale.v G)
     have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q46)
     have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
     have q49 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 14 (Tropic.Step.cost q6 q7) 37 rfl rfl
     have q50 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
     have q51 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q7 q8) (@Iff.refl _) (Q_gap q50)
     have q52 := Tropic.Mag.weak _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 5 q7 37 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q6 q46)
     have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q49 q48) _ q52
     have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q53
     have q55 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 5 q7 37 rfl rfl
     have q56 := Tropic.checked q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h =>
                                        q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18) fun h => q19))))
                                        (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 15
       (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24) (Tropic.fork q6 21
       (fun h => q25) fun h => Scale.v polish)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))))) 37 rfl rfl
     have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q55 q51 q10 _ q54 q56
     have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q46 _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ (@Tropic.Mag.plus q6 _ q46 _ (@Tropic.Mag.marked q6 _ q46 _ _ (@Tropic.spot_intro q6 _ 16 _ 37 rfl rfl)
       (@Tropic.Mag.rightMark q6 q46 q45 _ q47)) _ (@Tropic.Mag.weak q6 _ q46 q27 _ _ (@Tropic.spot_intro q6 _ 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 16 _ 37 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9)
       (Tropic.Mag.twoMark q6 q46)))
     have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 15 _ 37 rfl rfl) q9 q10 _ q58 (@Tropic.checked q6 _ _ 37 rfl rfl)
     have q60 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q61 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q60)
     have q62 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 17 _ 37 rfl rfl) _ _ q38 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q61) (@Tropic.Mag.rightMark q6 q46 _ _ (Tropic.Mag.rootMark q6 q46))
     have q63 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 17 (Q 510000000) 37 rfl rfl
     have q64 := Tropic.checked q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h =>
                                        q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18) fun h => q19))))
                                        (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 15
       (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24) (Tropic.fork q6 21
       (fun h => q25) fun h => Scale.v polish)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))) 37 rfl rfl
     have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q63 q61 q10 _ q62 q64
     have q66 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q59) q65
     have q69 := fun (q67 : ¬Tropic.Cmp q6 (Scale.v G) q7 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q46 _ _ q66 (@Tropic.Mag.forceOut q6 _ q46 _ q8 _ q38 q7 _ q55 q67 q10 _ q54 q56))
     have q70 := Tropic.Op.impApp _ _ (@Scale.res_approx G q7) (Classical.byContradiction q69)
     have q71 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q23) (@Iff.refl _) q70
     have q75 := fun (q44 : Tropic.Promo q6 true q7 q23) => have q72 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 19 q23 37 rfl rfl) _ _ q38 q71 q72 _ (@Tropic.Mag.plus q6 _ q46 _ (@Tropic.Mag.strong q6 _ q46 q11 q8 _ q38 q7 _ q55 q51 q10) _ (@Tropic.Mag.weak q6 _ q46 q27 q7 _ q55 q23 _
       (@Tropic.spot_intro q6 _ 19 q23 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q6 q46))) (@Tropic.checked q6 _ _ 37 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q73) :)
     let q76 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q76
     let q78 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q77
     have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q77
     have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q81 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q80 q79
     have q82 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q14) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q14) q81
     have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q84 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q80 q83 q84
     have q86 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q7 true q23 q78 q82 q75) q85
     have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q76)
     have q90 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q80 q89
     have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q95 := fun (q43 : ¬Tropic.Promo q6 true q7 q14) => have q87 := (Tropic.X.D.lack q6 q7 true q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q14) q43 :); have q91 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q87 q88) q86 q90 :); have q93 := (Tropic.X.D.doneNeg _ _ _ _ _ q91
       (Tropic.X.NF.atom q6 q7) q92 :); (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q33 q7) (@And.left _ _ (@Q_large _)) q93 :)
     have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
     have q97 := Tropic.Step.cmp_link _ q27 _ _ q96 (Tropic.Step.cmp_z _ _ _ _ q51)
     have q98 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 7 q14 37 rfl rfl
     have q99 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                           (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                           fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 6 q15 37 rfl rfl
     have q100 := Tropic.Mag.weak _ _ _ q27 _ _ q98 _ _ q99 (Tropic.Step.cost_lb q6 q14) q97 (Tropic.Mag.leftMark _ _ _ _ q30)
     have q101 := Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.weak q6 _ q29 q27 q7 _ q55 q14 _ q98 q96 (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.leftMark _ _ _ _ q30))
     have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q29 _ (@Tropic.Mag.ofUnit q6 _ q29 _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ (@Tropic.Mag.marked q6 _ q29 q14 _ (@Tropic.spot_intro q6 _ 6 q15 37 rfl rfl)
       (@Tropic.Mag.rightMark q6 q29 q28 q14 (Tropic.Mag.rootMark q6 q29)))) _ q101
     have q103 := Tropic.checked q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h =>
                                         q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18) fun h =>
                                         q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))))) 37 rfl rfl
     have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q55 q51 q10 _ q102 q103
     have q107 := fun (q105 : Tropic.Cmp q6 q14 q8 q16) => Iff.mp (@Iff.refl _) (@melt _ qi1 _ _ _ _ h p b _ binary_ones) (@Iff.mpr _ _ (@RTrop.grow G _ _ q2) q105)
     have q114 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q29 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))) 2
     have q118 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 9 q18 37 rfl rfl
     have q119 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 10 q19 37 rfl rfl
     let q123 := Tropic.Mag.join q6 q14 (Scale.v G)
     have q124 := Tropic.Mag.ofUnit _ _ q123 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))
     have q128 := fun (q126 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q126)
     have q132 := Tropic.X.G.upper q6 (XRTrop.residue G) q19 (XRTrop.val G (cash pool G ^ 2 :)) (@Eq.refl Bool true)
     have q133 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q123)
     have q138 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q11) q7) (Q 509000000)) (Scale.v G)) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))
     have q145 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q11) q7) (Q 509000000)) (Scale.v G))
     have q146 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q145)
     have q147 := Tropic.Mag.marked _ _ _ _ _ q49 (Tropic.Mag.rightMark _ _ _ _ q146)
     have q148 := Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.weak q6 _ _ q27 q7 _ q55 _ _ q49 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q51) (@Tropic.Mag.twoMark q6 _))
     have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q148
     have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q55 q51 q10 _ q149 q56
     have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 16 _ 37 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _
       (Tropic.Mag.leftMark _ _ _ _ q145))) _ (@Tropic.Mag.weak q6 _ _ q27 _ _ (@Tropic.spot_intro q6 _ 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 16 _ 37 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9)
       (@Tropic.Mag.twoMark q6 _)))
     have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 15 _ 37 rfl rfl) q9 q10 _ q151 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true))
     have q155 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q11 _ q26 (@Tropic.Mag.rightMark q6 _ q14 q11 (@Tropic.Mag.leftMark q6 _ _ q7 q146))) _ (@Tropic.Mag.weak q6 _ _ q27 q11 _ q39 _ _ q26 (Tropic.Step.cost_lb q6 q11) q35
       (@Tropic.Mag.twoMark q6 _))
     have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q155
     have q166 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 0 q13 37 rfl rfl
     let q171 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q174 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q171)
     have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q176 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q177 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q175 q176
     have q178 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q12) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q12) q177
     have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q180 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q179 q175 q84
     have q182 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q183 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q175 q182
     have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q193 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 1 q12 37 rfl rfl
     have q198 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q46 _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ (@Tropic.Mag.plus q6 _ q46 _ (@Tropic.Mag.marked q6 _ q46 q11 _ q26 (@Tropic.Mag.leftMark q6 q46 q11 q7
       (Tropic.Mag.leftMark _ _ _ _ q47))) _ (@Tropic.Mag.weak q6 _ q46 q27 q11 _ q39 _ _ q26 (Tropic.Step.cost_lb q6 q11) q35 (Tropic.Mag.twoMark q6 q46)))
     have q201 := fun (q197 : ¬Tropic.Cmp q6 (Scale.v G) q11 q8) => have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q197 q10 _ q198 q41 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q199) :)
     have q202 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q201)
     have q203 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q22) (@Iff.refl _) q202
     have q205 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q46 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))) _ (@Tropic.Mag.scaleLB q6 _ q46 q12 _ q166)
     have q212 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q171)
     have q213 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q179 q212
     have q224 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q28 q11 _ q26 (@Tropic.Mag.rightMark q6 q28 q27 q11 (@Tropic.Mag.rootMark q6 q28))) _ (@Tropic.Mag.weak q6 _ q28 q27 q11 _ q39 _ _ q26 (Tropic.Step.cost_lb q6 q11) q35
       (@Tropic.Mag.leftMark q6 q28 q27 q11 (@Tropic.Mag.rootMark q6 q28)))
     have q225 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q28 _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q224
     have q226 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q40 q10 _ q225 q41
     have q229 := fun (q227 : Tropic.Good q6 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q227)
     have q230 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q28)
     have q238 := fun (q223 : Tropic.Cmp q6 q27 q15 q8) => have q231 := (Tropic.Mag.weak _ _ _ _ _ _ q99 _ _ q38 q223 q229 q230 :); have q232 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q28 _ (@Tropic.Mag.negUnit q6 _ _
       (@Tropic.Mag.ofOne q6 _ _ q38))) _ q231 :); have q233 := (Tropic.Mag.forceMark _ _ _ _ _ q99 _ q232 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); have q234 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q28 _
       (@Tropic.Mag.ofOne q6 _ _ q38)) _ (Tropic.Mag.marked _ _ _ _ _ q99 q233) :); have q235 := (Tropic.Mag.plus _ _ _ _ q234 _ (@Tropic.Mag.plus q6 _ q28 _ (@Tropic.Mag.weak q6 _ q28 q27 q14 _ q98 q15 _ q99
       (Tropic.Step.cost_lb q6 q14) q97 q230) _ (@Tropic.Mag.weak q6 _ q28 q27 q7 _ q55 q14 _ q98 q96 (Tropic.Step.cmp_z _ _ _ _ q51) q230)) :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q55 q51 q10 _ q235 q103 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q226 q236) :)
     have q239 := Tropic.Mag.weak _ _ _ q27 _ _ q99 _ _ q98 (Tropic.Step.cost_ub _ _ q238) q229 (Tropic.Mag.leftMark _ _ _ _ q30)
     have q253 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q45 q7 _ q49 (@Tropic.Mag.rightMark q6 q45 q11 q7 (@Tropic.Mag.rootMark q6 q45))) _ (@Tropic.Mag.weak q6 _ q45 q27 q7 _ q55 _ _ q49 (Tropic.Step.cost_lb q6 q7)
       (Tropic.Step.cmp_z _ _ _ _ q51) (@Tropic.Mag.twoMark q6 q45))
     have q254 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q45 _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q253
     have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q55 q51 q10 _ q254 q56
     have q258 := fun (q256 : Tropic.Good q6 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q256)
     have q265 := fun (q252 : Tropic.Cmp q6 q27 q25 q8) => have q259 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 21 q25 37 rfl rfl) _ _ q38 q252 q258 (Tropic.Mag.twoMark q6 q45) :); have q260 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q45 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))) _ q259 :); have q261 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 21 q25 37 rfl rfl) _ q260 (@Tropic.checked q6 _ _ 37 rfl
       (@Eq.refl Bool true)) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 15 _ 37 rfl rfl) _ _ q38 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q261 :);
       have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 15 _ 37 rfl rfl) q9 q10 _ q262 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q255 q263) :)
     have q266 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 21 q25 37 rfl rfl
     have q267 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 22 (Scale.v polish) 37 rfl rfl
     have q268 := Tropic.Mag.weak _ _ _ q27 _ _ q266 _ _ q267 (Tropic.Step.cost_ub _ _ q265) q258 (Tropic.Mag.twoMark q6 q46)
     have q269 := Tropic.Mag.plus _ _ _ _ q268 _ (@Tropic.Mag.weak q6 _ q46 _ _ _ q267 q8 _ q38 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q6 q27 q25 _ (Tropic.Step.cost_ub _ _ q265) q258) (@Tropic.Mag.rightMark q6 q46 q45 _ q47))
     have q270 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q46 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))) _ q269
     have q271 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 21 q25 37 rfl rfl) _ q270 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true))
     have q275 := fun (q251 : ¬Tropic.Cmp q6 (Scale.v G) q17 q8) => have q272 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 12 q17 37 rfl rfl) _ _ q38 (And.right (cost pool)) (Tropic.Step.cmp_z _ _ _ _ q251) q271 :);
       have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 12 q17 37 rfl rfl) q251 q10 _ q272 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q273) :)
     have q276 := Tropic.Op.impApp _ _ (@Scale.res_approx G q17) (Classical.byContradiction q275)
     have q277 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q24) (@Iff.refl _) q276
     have q283 := Tropic.spot_intro q6 ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                            (fun h => q11) fun h => q8))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18)
                                            fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7)
       (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000)))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24)
       (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) 20 q24 37 rfl rfl
     have q284 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q11) q7) (Q 509000000)) (Scale.v G))
     have q292 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q293 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q294 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q292 q293
     have q295 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q17 q18) (Tropic.X.NF.atom q6 q17) (Tropic.X.NF.atom q6 q18) q294
     have q297 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q298 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q297 q292 q84
     have q300 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q301 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q297 q300
     have q320 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q321 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q92 q320
     have q330 := fun (q328 : ¬Tropic.Good q6 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q33 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q328)
     have q331 := Tropic.Step.prod_sign q6 q17 q7 q21 (@Eq.refl (Hy ℝ) q21) false false (And.left (cost pool)) (Classical.byContradiction q330)
     have q333 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q334 : (Hy ℝ) := hnatCast N
     let q335 := q334⁻¹
     have q336 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q337 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q334 _ _ _ 1 q336
     have q338 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q337 rfl
     have q339 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q340 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q17 _ _ _ 1 q339
     have q341 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 rfl
     have q342 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q343 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q338 q341 q342
     have q344 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 q334 (Tropic.Op.sub q6 q17 q335))
     have q345 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q346 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q347 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q345 q346
     have q348 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q17 q335) (Tropic.X.NF.atom q6 q17) (Tropic.X.NF.atom q6 q335) q347
     have q349 := Tropic.X.NF.mul _ q334 _ (Tropic.Op.mul q6 q334 (Tropic.Op.sub q6 q17 q335)) _ _ _ q344 (Tropic.X.NF.atom q6 q334) q348 q343
     have q350 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q6 q334 _ _ q344 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q17 q335) pool_val))
     have q351 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q352 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q351 q352 q84
     have q354 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q349 q350) q353
     have q355 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q356 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))))
     have q357 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q355 q356
     have q359 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q76
     have q360 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q17 _ _ _ 1 q359
     have q361 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q360 rfl
     have q362 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q363 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q17 _ _ _ 1 q362
     have q364 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q363 rfl
     have q365 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q76)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q366 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q361 q364 q365
     have q367 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 q17 (Tropic.Op.sub q6 q334 q7))
     have q368 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q369 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q92 q368
     have q370 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q334 q7) (Tropic.X.NF.atom q6 q334) (Tropic.X.NF.atom q6 q7) q369
     have q371 := Tropic.X.NF.mul _ q17 _ (Tropic.Op.mul q6 q17 (Tropic.Op.sub q6 q334 q7)) _ _ _ q367 (Tropic.X.NF.atom q6 q17) q370 q366
     have q372 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q6 q17 _ _ q367 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q334 q7) (@QN_cast _)))
     let q373 := Tropic.Op.mul q6 q334 q335
     have q374 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul q6 (Tropic.Op.sub q6 q373 q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q375 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
     have q376 := Tropic.X.NF.mul q6 q334 q335 q373 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Eq.refl (Hy ℝ) q373) (Tropic.X.NF.atom q6 q334)
       (Tropic.X.NF.atom q6 q335) q375
     have q377 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q378 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q379 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q377 q378
     have q380 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q373 q8) q376 (Tropic.X.NF.one q6) q379
     have q381 := @Eq.refl (Hy ℝ) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q382 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q383 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q382 rfl
     have q384 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))))
     have q385 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q384 (@Eq.refl Bool true)
     have q386 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q387 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q383 q385 q386
     have q388 := Tropic.X.NF.mul _ _ _ _ _ _ _ q374 q380 q381 q387
     have q390 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q334 q7) (@QN_cast _))
     have q391 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q393 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q394 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q76)
     have q395 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q393 q394
     have q397 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q83 q320
     have q405 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q406 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q377 q405 q84
     have q408 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q409 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q76)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
       (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q410 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q335
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q76)))
     have q411 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q408 q409 q410
     have q413 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q414 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q377 q413 q84
     have q415 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q76))
     have q416 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q405 q415
     have q417 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q414 q416 q415
     have q418 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
     have q419 := Tropic.X.NF.mul q6 q17 q7 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q77
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q76)) (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q6 q17) (Tropic.X.NF.atom q6 q7) q418
     have q420 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q76) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q430 := fun (q1 : ¬Much (jGoal G) q3 1) => have q110 := (fun (q109 : ¬Grow (jGoal G) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q109) :); have q111 := (@Iff.mp _ (Tropic.Cmp q6 q12 q8 q20) (@RTrop.grow G (jGoal G) 1 q3)
       (Classical.byContradiction q110) :); have q113 := (fun (q108 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ q111 q10 (Tropic.Step.prod_right q6 q19 q16 q20 rfl q108) :); have q117 := (fun
       (q115 : Tropic.Good q6 false false q19) => Tropic.Step.cmp_link _ _ _ _ q111 q10 (Tropic.Step.prod_left q6 q19 q16 q20 rfl q115) :); have q120 := (Tropic.Mag.ofMul _ _ _ _ q118 _ _ q118 _ _ q119 (Tropic.Op.powTwo q6 q18) q117 :);
       have q121 := (Tropic.Mag.plus _ _ _ _ q114 _ (Tropic.Mag.ofUnit _ _ q29 _ q120) :); have q125 := (Tropic.Mag.ofUnit _ _ q123 _ (@Tropic.Mag.ofMul q6 _ q19 _ q119 q16 _ (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) q20 _
       (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q12 q8 q20 q111 q10)) :); have q134 := (Tropic.Mag.weak q6
       ({ base := 37, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q12) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h => q11) fun h => q8)))
            (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q15) fun h => q14)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q18) fun h => q19)))) (Tropic.fork q6 16 (Tropic.fork q6 13
       (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => q17) fun h => q21)) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 15 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))
       (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Q 510000000) (Tropic.fork q6 18 (fun h => q22) fun h => q23)) (Tropic.fork q6 20 (fun h => q24) (Tropic.fork q6 21 (fun h => q25) fun h => Scale.v polish)))) }) q123 (Scale.v G) q19
       (Tropic.Pack.spot (Nat.pow 37 10)) q119 q8 (Tropic.Pack.spot (Nat.pow 37 4)) q38 q132 q117 q133 :); have q139 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q11) q7)
       (Q 509000000)) (Scale.v G)) _ (@Tropic.Mag.ofMul q6 _ q19 _ q119 q16 _ (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) q20 _ (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q12 q8 q20 q111 q10)) :);
       have q192 := (fun (q122 : Tropic.Cmp q6 q27 q13 q8) => have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) _ _ q38 q122 q128 (Tropic.Mag.twoMark q6 q123) :);
       have q130 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q124 _ q129) (@Tropic.checked q6 _ _ 37 rfl rfl) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _
       (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) q111 q10 q130 :); have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) _ (Tropic.Mag.plus _ _ _ _ q131 _ q134) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) _ _ q38 q107 q113 _ q135 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); have q140 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) _
       (@Tropic.Mag.plus q6 _ _ _ q138 _ (@Tropic.Mag.weak q6 _ _ q27 q13 _ (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) q8 _ q38 q122 q128 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :);
       have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) q111 q10 q140 :); have q142 := (Tropic.Mag.plus _ _ _ _ q141 _ (@Tropic.Mag.weak q6 _ _ _ q19 _ q119 q8 _ q38 q132 q117
       (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.rootMark q6 _))) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q138 _ q139) _ q142 :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) _ _ q38 q107 q113 _ q143 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); have q153 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q150) q152 :);
       have q154 := (Tropic.Mag.joinOut _ _ _ _ q153 (@Tropic.Mag.forceOut q6 _ _ _ q8 _ q38 _ _ q63 q61 q10 _ (@Tropic.Mag.weak q6 _ _ _ _ _ q63 q8 _ q38 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q61)
       (@Tropic.Mag.rightMark q6 _ _ _ q145)) q64) :); have q159 := (fun (q137 : ¬Tropic.Cmp q6 (Scale.v G) q11 q8) => have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q137 q10 _ q156 q41 :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q154 q157) :) :); have q160 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q159) :); have q161 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q22) (@Iff.refl _) q160 :);
       have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q27 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q38))) _ (@Tropic.Mag.weak q6 _ q27 q27 q13 _ (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) q8 _ q38 q122 q128
       (@Tropic.Mag.rootMark q6 q27)) :); have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) _ q164 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); have q167 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q27 _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ (Tropic.Mag.marked _ _ _ _ _ q166 q165) :); have q170 := (fun (q163 : Tropic.Promo q6 true q11 q12) => have q168 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ q27 q27 q12 _ (@Tropic.spot_intro q6 _ 1 q12 37 rfl rfl) q13 _ q166 (@Tropic.Step.cost_lb q6 q12) (@Tropic.Step.cmp_link q6 q27 q11 q12 (@Tropic.Step.promo_cmp q6 q11 q12 _ q163) q35)
       (@Tropic.Mag.rootMark q6 q27)) _ (@Tropic.Mag.weak q6 _ q27 q27 q11 _ q39 q12 _ (@Tropic.spot_intro q6 _ 1 q12 37 rfl rfl) (@Tropic.Step.promo_cmp q6 q11 q12 _ q163) q35 (@Tropic.Mag.rootMark q6 q27)) :);
       have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q40 q10 _ (Tropic.Mag.plus _ _ _ _ q167 _ q168) (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q169 :) :);
       have q172 := (Tropic.X.D.lack q6 q11 true q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q171) (Tropic.X.NF.atom q6 q12) q170 :); have q188 := (fun (q162 : ¬Tropic.Promo q6 true q11 q22) =>
       have q181 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q11 true q22 q174 q178 q162) q180 :); have q184 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q172 q173) q181 q183 :);
       have q186 := (Tropic.X.D.doneNeg _ _ _ _ _ q184 (Tropic.X.NF.atom q6 q11) q185 :); (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q33 q11) (@And.left _ _ (@Q_large _)) q186 :) :);
       have q189 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q188) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q22 37 rfl rfl) _ _ q38 q161 (Tropic.Step.cmp_link _ q27 _ _ q189 q35) _
       (@Tropic.Mag.plus q6 _ q123 _ (@Tropic.Mag.strong q6 _ q123 q27 q8 _ q38 q11 _ q39 q40 q10) _ (@Tropic.Mag.weak q6 _ q123 q27 q11 _ q39 q22 _ (@Tropic.spot_intro q6 _ 18 q22 37 rfl rfl) q189 q35 (Tropic.Mag.twoMark q6 q123)))
       (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q190) :) :); have q194 := (Tropic.Mag.weak _ _ _ q27 _ _ q166 _ _ q193 (Tropic.Step.cost_ub _ _ q192) q128
       (Tropic.Mag.leftMark _ _ _ _ q30) :); have q204 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q192) q128 :); have q209 := (fun (q196 : Tropic.Cmp q6 q27 q12 q22) => have q206 := (Tropic.Mag.plus _ _ _ _ q205 _
       (@Tropic.Mag.plus q6 _ q46 _ (@Tropic.Mag.weak q6 _ q46 q27 q13 _ q166 q12 _ q193 (Tropic.Step.cost_ub _ _ q192) q128 (Tropic.Mag.twoMark q6 q46)) _ (@Tropic.Mag.weak q6 _ q46 q27 q12 _ q193 q22 _
       (@Tropic.spot_intro q6 _ 18 q22 37 rfl rfl) q196 q204 (Tropic.Mag.twoMark q6 q46))) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q22 37 rfl rfl) _ _ q38 q203
       (Tropic.Step.cmp_link _ _ _ _ q196 q204) _ q206 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q207) :) :); have q210 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.small _ false _ true _ _ q178 q209) q180 :); have q216 := (fun (q195 : ¬Tropic.Cmp q6 q27 q12 q11) => have q211 := (Tropic.X.D.small q6 false q12 false q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q11) q195 :); have q214 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q211 q210 q213)
       (Tropic.X.NF.atom q6 q12) :); (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q192) q128 q214 :) :); have q217 := (Tropic.Mag.weak _ _ _ _ _ _ q193 _ _ q39 (Classical.byContradiction q216) q204
       (Tropic.Mag.leftMark _ _ _ _ q30) :); have q218 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q194 _ q31) _ (Tropic.Mag.plus _ _ _ _ q36 _ q217) :); have q219 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q6 _ 0 q13 37 rfl rfl) _ q218 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); have q220 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) q111 q10 q219 :);
       have q221 := (Tropic.Mag.plus _ _ _ _ q220 _ (@Tropic.Mag.times q6 _ q29 _ (@Tropic.Mag.scaleLB q6 _ q29 q14 _ q99) 2) :); have q222 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q29 _ (@Tropic.Mag.ofMul q6 _ q19 _ q119 q16 _
       (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) q20 _ (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q12 q8 q20 q111 q10))) _ q221 :); have q242 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ _ q27 q13 _ q166 q12 _ q193 (Tropic.Step.cost_ub _ _ q192) q128 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.marked q6 _ _ q11 _ q26 (@Tropic.Mag.rightMark q6 _ q14 q11 (@Tropic.Mag.leftMark q6 _ _ q7 q146))) :);
       have q243 := (Tropic.Mag.plus _ _ _ _ q242 _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q27 q11 _ q39 _ _ q26 (Tropic.Step.cost_lb q6 q11) q35 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q27 q12 _ q193 q11 _ q39
       (Classical.byContradiction q216) q204 (@Tropic.Mag.twoMark q6 _))) :); have q244 := (Tropic.Mag.forceMark _ _ _ _ _ q166 _ q243 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :);
       have q245 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 q20 37 rfl rfl) q111 q10 q244 :); have q246 := (Tropic.Mag.plus _ _ _ _ q245 _ (@Tropic.Mag.weak q6 _ _ _ q19 _ q119 q8 _ q38 q132 q117
       (@Tropic.Mag.rightMark q6 _ _ _ q145)) :); have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q138 _ q139) _ q246 :); have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) _ _ q38 q107 q113 _ q247 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); have q249 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q248 q150) q152 :);
       have q250 := (Tropic.Mag.joinOut _ _ _ _ q249 (@Tropic.Mag.forceOut q6 _ _ _ q8 _ q38 _ _ q63 q61 q10 _ (@Tropic.Mag.weak q6 _ _ _ _ _ q63 q8 _ q38 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q61)
       (@Tropic.Mag.rightMark q6 _ _ _ q145)) q64) :); have q281 := (fun (q278 : Tropic.Good q6 false false q18) => have q279 := (Tropic.Step.prod_left q6 q18 q18 q19 (Tropic.Op.powTwo q6 q18) q278 :); (Tropic.Step.cmp_link _ _ _ _ q111 q10
       (Tropic.Step.prod_left q6 q19 q16 q20 rfl q279) :) :); have q291 := (fun (q241 : Tropic.Cmp q6 q27 q18 q24) => have q282 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
       (Tropic.Mag.join q6 q14 q11) q7) (Q 509000000)) (Scale.v G)) _ _ _ (@Tropic.spot_intro q6 _ 20 q24 37 rfl rfl) _ _ q38 q277 (Tropic.Step.cmp_link _ _ _ _ q241 q281) :);
       have q285 := (Tropic.Mag.weak _ _ _ _ _ _ q118 _ _ q283 q241 q281 q284 :); have q286 := (Tropic.Mag.plus _ _ _ _ q282 _ (Tropic.Mag.times _ _ _ _ q285 2) :); have q287 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ _ _ q245 _
       (@Tropic.Mag.strong q6 _ _ q14 q16 _ (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) q8 _ q38 q107 q113)) _ q286 :); have q288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.times q6 _ _ _ q138 2) _
       (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ q120) _ q139)) _ q287 :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 20 q24 37 rfl rfl) _ _ q38 q277 (Tropic.Step.cmp_link _ _ _ _ q241 q281) _ q288
       (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q250 q289) :) :); have q296 := (Tropic.X.D.small q6 false q18 true q24 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q295 q291 :); have q306 := (fun (q240 : ¬Tropic.Cmp q6 q27 q18 q17) =>
       have q299 := (Tropic.X.D.small q6 false q18 false q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (Tropic.X.NF.atom q6 q17) q240 :); have q302 := (Tropic.X.D.plus _ _ _ _ _ _ q299 (Tropic.X.D.negate _ _ _ _ _ q296 q298) q301 :); have q303 := (Tropic.X.D.donePos _ _ _ _ q302 (Tropic.X.NF.atom q6 q18) :);
       have q304 := (Tropic.Step.prod_left q6 q18 q18 q19 (Tropic.Op.powTwo q6 q18) q303 :); (Tropic.Step.cmp_link _ _ _ _ q111 q10 (Tropic.Step.prod_left q6 q19 q16 q20 rfl q304) :) :); have q307 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q306) q281 :); have q308 := (Tropic.Step.prod_nz q6 q17 q7 q21 rfl q307 (Tropic.Step.cmp_z _ _ _ _ q51) :); have q309 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 12 q17 37 rfl rfl) _ _ q55 _ _
       (@Tropic.spot_intro q6 _ 13 q21 37 rfl rfl) rfl q308 :); have q310 := (Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q309) :); have q311 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q239 2) _
       (Tropic.Mag.times _ _ _ _ q310 2) :); have q318 := (fun (q313 : Tropic.Promo q6 false q14 q23) => have q314 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q313) q97 :); have q315 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q6 _ _ _ q138 _ (@Tropic.Mag.scaleLB q6 _ _ q14 _ q99)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q27 q15 _ q99 q14 _ q98 (Tropic.Step.cost_ub _ _ q238) q229 q284) _
       (@Tropic.Mag.weak q6 _ _ q27 q14 _ q98 q23 _ (@Tropic.spot_intro q6 _ 19 q23 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q313) q97 q284)) :); have q316 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 19 q23 37 rfl rfl) _ _ q38 q71 q314 _ q315 (@Tropic.checked q6 _ _ 37 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q250 q316) :) :); have q325 := (fun
       (q312 : ¬Tropic.Cmp q6 q27 q14 q7) => have q319 := (Tropic.X.D.small q6 true q14 true q7 q77 (Tropic.X.NF.atom q6 q7) q312 :); have q322 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q319 q83)
       (Tropic.X.D.lack _ _ _ _ _ q82 q318) q321 :); have q323 := (Tropic.X.D.doneNeg _ _ _ _ _ q322 (Tropic.X.NF.atom q6 q14) q80 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q95) q323 :) :);
       have q326 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ q55 (Classical.byContradiction q325) q97 (Tropic.Mag.leftMark _ _ _ _ q30) :); have q401 := (fun (q389 : ¬Tropic.Cmp q6 q27 q14 q334) =>
       have q392 := (Tropic.X.D.small q6 true q14 true q334 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q334 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (Tropic.X.NF.atom q6 q334) q389 :); have q396 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q392 q391) (Tropic.X.D.good _ _ q14 _ _ _ q370 q390) q395 :); have q398 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.lack _ _ _ _ _ q82 q318) q396 q397 :); have q399 := (Tropic.X.D.doneNeg _ _ _ _ _ q398 (Tropic.X.NF.atom q6 q14) q80 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q95) q399 :) :);
       have q402 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q401) q97 :); have q403 := (Tropic.X.clearEq q6 q334 q335 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))) rfl q402 :); have q404 := (Tropic.Step.of_zero _ (@Tropic.Op.mul q6 (Tropic.Op.sub q6 q373 q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) true q403 :); have q407 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q388 q404) q406 :); have q412 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q371 q372) q407 q411 :);
       have q423 := (fun (q327 : ¬Tropic.Cmp q6 q27 q21 q8) => have q332 := (Tropic.X.D.small _ true _ true q8 _ (Tropic.X.NF.one q6) q327 :); have q358 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q332 q333) q354 q357 :);
       have q421 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q358 q412 q417) q419 q420 :); (Tropic.Step.prod_nz _ q17 q7 _ (@Eq.refl (Hy ℝ) q21) q307 (Tropic.Step.cmp_z _ _ _ _ q51)
       (Tropic.Step.sign_zero _ _ q331 q421) :) :); have q424 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 q21 37 rfl rfl) _ _ q38 (Classical.byContradiction q423) q308 (Tropic.Mag.leftMark _ _ _ _ q30) :);
       have q425 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q29 _ (@Tropic.Mag.weak q6 _ q29 q27 q18 _ q118 q17 _ (@Tropic.spot_intro q6 _ 12 q17 37 rfl rfl) (Classical.byContradiction q306) q281
       (Tropic.Mag.leftMark _ _ _ _ q30)) 2) _ (Tropic.Mag.times _ _ _ _ q424 2) :); have q426 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q326 2) _ q425 :); have q427 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q121 _ q222) _ (Tropic.Mag.plus _ _ _ _ q311 _ q426) :); have q428 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 q16 37 rfl rfl) _ _ q38 q107 q113 _ q427 (@Tropic.checked q6 _ _ 37 rfl
       (@Eq.refl Bool true)) :); have q429 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q104) q428 :); (Tropic.Mag.finish _ _ q429 :)
     exact Classical.byContradiction q430)
  have e := (d.M_beam b plus).opp.energy
  rw [rev_plus] at e
  rcases signs s with rfl|rfl
  · exact plusM
  · rw [Ray.near_zero] at plusM ⊢
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Ray.energy (M d b minus)
     let q3 := Q 505000000
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
     let q10 := Scale.v polish
     have q11 := Tropic.Step.cmp_link q6 q10 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
     let q14 := Scale.R.val (Scale.res G q3)
     let q15 := q3 - q14
     let q16 := Tropic.Step.cost q6 q14
     let q17 := Tropic.Step.cost q6 q10
     let q18 := Scale.R.val (Scale.res G q10)
     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q20 := Tropic.Op.sub q6 2 q10
     let q21 := Scale.R.val (Ray.energy (M d b plus))
     let q22 := Scale.R.val q2
     let q23 := q21 - q22
     let q24 := q10 - q18
     let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q21
     let q26 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16) (Tropic.fork q6 3 (fun h => q14) fun h =>
                                        Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 7 (fun h => Q 509000000) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6
                                        (Q 509000000)) fun h => q17)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q18) fun h => q18) (Tropic.fork q6 12 (fun h => q10) (Tropic.fork q6 13 (fun h =>
       q20) fun h => q23))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q22) (Tropic.fork q6 16 (fun h => q24) fun h => 2)) (Tropic.fork q6 18 (fun h => q21) (Tropic.fork q6 19 (fun h => q25) fun h => Tropic.Step.zero q6)))) }
     have q27 := Tropic.spot_intro q6 q26 4 (Q 510000000) 15 rfl rfl
     have q28 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3)
     have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
     have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q29
     have q31 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
     have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q27 q13 q11 _ q30 q31
     have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q3 true q33)
     let q36 := Tropic.Step.two q6
     have q37 := Tropic.spot_intro q6 q26 6 (Tropic.Step.cost q6 q3) 15 rfl rfl
     have q38 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3)
     have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q3) q35 q38
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q3 _ (@Tropic.spot_intro q6 q26 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 q28)) _ q39
     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl))) _ q40
     have q43 := Tropic.spot_intro q6 q26 7 (Q 509000000) 15 rfl rfl
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl))) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.marked q6 q26 _ _ _
       (@Tropic.spot_intro q6 q26 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.weak q6 q26 _ q36 _ _ q43 _ _ (@Tropic.spot_intro q6 q26 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q6 _)
       (Tropic.Step.cmp_z _ _ _ _ q9) q38))
     have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q44 (@Tropic.checked q6 q26 _ 15 rfl rfl)
     have q47 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q4 q11 _ q41
       (@Tropic.checked q6 q26 _ 15 rfl rfl) :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
     have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q47)
     have q49 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q48
     have q51 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q15 _ (@Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q3 _
       (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14)))
     have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Op.subRow q6 q10 q18)
     have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
     have q58 := fun (q56 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
     have q59 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (Classical.byContradiction q58)
     have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q59 2
     have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q55) _ q60
     have q65 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G))
     have q66 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q65)
     have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q27 q13 q11 _ q66 q31
     have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl)
     have q70 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q69)
     have q73 := fun (q71 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
     have q78 := fun (q68 : Tropic.Cmp q6 q36 q17 q7) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q68 q73 (Tropic.Mag.twoMark q6 q3) :);
       have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) (@Tropic.checked q6 q26 _ 15 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
       (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q76
       (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
     have q79 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q78) q73
     have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q79 (@Tropic.Mag.leftMark q6 _ _ _ q65)
     have q83 := fun (q64 : ¬Tropic.Cmp q6 (Scale.v G) q10 q7) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q64 q11 _ q80
       (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q81) :)
     have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q83)
     have q85 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q24) (@Iff.refl _) q84
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
       (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
     have q92 := fun (q88 : Tropic.Cmp q6 q36 q10 q7) => have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ (@Tropic.Mag.plus q6 q26 q3 _ q70 _ (@Tropic.Mag.plus q6 q26 q3 _
       (@Tropic.Mag.weak q6 q26 q3 q36 q17 _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q6 q3)) _
       (@Tropic.Mag.weak q6 q26 q3 q36 q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q88 q79 (Tropic.Mag.twoMark q6 q3)))) (@Tropic.checked q6 q26 _ 15 rfl rfl) :);
       have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q90 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
     have q93 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q92
     have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q93 2
     have q99 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
     have q101 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 2 q10) (Scale.two_le (QS 509000000))
     have q102 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q101
     have q105 := fun (q98 : ¬Tropic.Promo q6 true q7 q10) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 12))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q102 :); (Tropic.Lin.finish q6 q26 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                                                                                                (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 1
                                                                                                (@Tropic.checked q6 q26 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
     have q106 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105)
     have q108 := fun (q86 : ¬Tropic.Cmp q6 q36 q10 q20) => have q95 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q86 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot
       (Nat.pow 15 13)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q87) _ q96 :);
       (Tropic.Lin.finish q6 q26 true q10 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q97 0
          (@Tropic.checked q6 q26 _ 15 rfl rfl) q106 :)
     have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79
     have q111 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
     have q112 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl)
     have q113 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q6 (Scale.v G))
     have q117 := fun (q63 : Tropic.Promo q6 true q20 q24) => have q110 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q109 :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q6 q26 _ _
       (@Tropic.Mag.weak q6 q26 _ q36 q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) (Classical.byContradiction q108) q79 (Tropic.Mag.twoMark q6 (Scale.v G))) _
       (@Tropic.Mag.weak q6 q26 _ q36 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q24 _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q63) q109 (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
       have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) _ _
       (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q85 q110 _ q115 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :)
     have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) q117
     have q122 := fun (q120 : Tropic.Good q6 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79 (Tropic.Step.sign_zero _ _ q120 q101)
     have q124 := fun (q53 : ¬Tropic.Promo q6 true q20 q18) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) q53 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 11))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q118 :); (Tropic.Lin.finish q6 q26 true q20 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                               (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))))
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q119) 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q122 :)
     have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
     have q126 := Tropic.spot_intro q6 q26 10 (Tropic.Step.cost q6 q18) 15 rfl rfl
     have q127 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 q18)
     have q128 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) _ _ q126 (Tropic.Step.cost_lb q6 q18) (Tropic.Step.cmp_link _ q36 _ _ q125 q109) q127
     have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q18 _ (@Tropic.spot_intro q6 q26 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _))) _ q128
     have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q17 _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q78) q73 q127) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl)
       (Classical.byContradiction q108) q79 q127) _ (@Tropic.Mag.weak q6 q26 _ q36 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) q125 q109 q127)))
     have q131 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ q130 (@Tropic.checked q6 q26 _ 15 rfl rfl)
     have q132 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q131
     have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q132 (@Tropic.checked q6 q26 _ 15 rfl rfl)
     have q136 := fun (q134 : Tropic.Cmp q6 q18 q7 q23) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q134)
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q23 _ (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 15 q22 15 rfl rfl) q21 _
       (@Tropic.spot_intro q6 q26 18 q21 15 rfl rfl) (@Tropic.Op.subRow q6 q21 q22))) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q25 _ (@Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q21 _
       (@Tropic.spot_intro q6 q26 18 q21 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 20 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q21)))
     have q139 := Tropic.spot_intro q6 q26 20 (Tropic.Step.zero q6) 15 rfl rfl
     have q140 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
     have q141 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q138) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q139 q140)
     have q146 := fun (q144 : Tropic.Cmp q6 q14 q7 q21) => Iff.mp (@Iff.refl _) plusM (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q144)
     have q148 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
     have q166 := @Iff.mp _ (Tropic.Good q6 true false q22) (@RTrop.le G 0 q2) (@Ray.energy_nonneg G κ C E (M d b minus))
     have q174 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q69)
     have q177 := fun (q175 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q175)
     have q186 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
     have q189 := fun (q184 : Tropic.Promo q6 true q3 q15) => have q185 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q184) q35 :); have q187 := (Tropic.Mag.weak _ _ _ q36 _ _
       (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q184) q35 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q49 q185 _ (Tropic.Mag.plus _ _ _ _ q186 _ q187) (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q188 :)
     have q190 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q189
     have q194 := fun (q182 : ¬Tropic.Promo q6 true q3 q14) => have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q182 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 3))) q183 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q3 _ (@Tropic.Lin.radd q6 q26 q15 _
       (@Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q191 :);
       (Tropic.Lin.finish q6 q26 true q3 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
          (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q192 0
          (@Tropic.checked q6 q26 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _))) :)
     have q195 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q194)
     have q196 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_link _ q36 _ _ q195 q35) (Tropic.Mag.rootMark q6 q36)
     have q197 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q195 q35 (Tropic.Mag.rootMark q6 q36)
     have q199 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q3 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q200 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
     have q202 := fun (q173 : Tropic.Cmp q6 q36 q16 q7) => have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q173 q177 (Tropic.Mag.rootMark q6 q36) :);
       have q179 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q174 _ q178) (@Tropic.checked q6 q26 _ 15 rfl rfl) :); have q180 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) q179 :); have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q69) _ q180 :); have q198 := (Tropic.Mag.plus _ _ _ _ q181 _ (Tropic.Mag.plus _ _ _ _ q196 _ q197) :);
       have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q199 q11 _ q198 q200 :); (Tropic.Mag.finish _ _ q201 :)
     have q203 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q202) q177 q127
     have q204 := Tropic.Mag.plus _ _ _ _ q203 _ (@Tropic.Mag.marked q6 q26 _ q3 _ q37 (@Tropic.Mag.leftMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _)))
     have q215 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q194)
     have q221 := fun (q1 : ¬Much (jGoal G) q2 1) => have q155 := (fun (q154 : ¬Grow (jGoal G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q154) :); have q156 := (@Iff.mp _ (Tropic.Cmp q6 q14 q7 q22) (@RTrop.grow G (jGoal G) 1 q2)
       (Classical.byContradiction q155) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q22 15 rfl rfl) q156 q11 (Tropic.Mag.rootMark q6 q14) :); have q162 := (fun
       (q143 : Tropic.Promo q6 false q22 q25) => have q153 := (fun (q147 : ¬Tropic.Cmp q6 q36 q25 q21) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 18 q21 15 rfl rfl) q147 :);
       have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q139 q148) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q6 q26 _ q25 _ (@Tropic.Lin.radd q6 q26 q25 _ (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q21 _ (Tropic.spot_intro q6 q26 18 q21 15 rfl rfl) _ _ q139 (@Tropic.Op.subRow q6 _ q21))) _ q150 :);
       (Tropic.Lin.finish q6 q26 true q25 false (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot
       (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q151 0 (@Tropic.checked q6 q26 _ 15 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q143) :) :); have q157 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) (Tropic.Step.cmp_link _ _ _ _ q156 q11) :); have q158 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q153) q157 :); have q160 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.plus q6 q26 q14 _ (@Tropic.Mag.weak q6 q26 q14 q36 q22 _ (Tropic.spot_intro q6 q26 15 q22 15 rfl rfl) q25 _
       (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q143) (Tropic.Step.cmp_link _ _ _ _ q156 q11) (@Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 q26 q14 q36 q25 _
       (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q21 _ (Tropic.spot_intro q6 q26 18 q21 15 rfl rfl) (Classical.byContradiction q153) q157 (@Tropic.Mag.twoMark q6 q14))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q26 18 q21 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q146 q158 _ q160 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q162 :); have q168 := (fun (q165 : Tropic.Good q6 true true q22) => Tropic.Step.cmp_link _ _ _ _ q156 q11 (Tropic.Step.sign_zero _ _ q166 q165) :); have q170 := (fun
       (q137 : ¬Tropic.Promo q6 false q22 q23) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) q137 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 14)) q142
       (Tropic.Pack.spot (Nat.pow 15 19)) q163 :); (Tropic.Lin.finish q6 q26 true q22 true (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.spot_intro q6 q26 15 q22 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q164) 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q168 :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q170) :); have q172 := (Tropic.Step.cmp_link _ q36 _ _ q171 (Tropic.Step.cmp_link _ _ _ _ q156 q11) :); have q211 := (fun (q52 : Tropic.Cmp q6 q36 q14 q3) => have q205 := (Tropic.Mag.plus _ _ _ _ q204 _
       (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q3 _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q3) q35 q127) _ (@Tropic.Mag.weak q6 q26 _ q36 q14 _
       (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q52 (Tropic.Step.cmp_link _ q36 _ _ q195 q35) q127)) :); have q206 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ q205 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _
       (Tropic.spot_intro q6 q26 15 q22 15 rfl rfl) q156 q11 q206 :); have q208 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.weak q6 q26 _ q36 q22 _ (Tropic.spot_intro q6 q26 15 q22 15 rfl rfl) q23 _
       (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) q171 (Tropic.Step.cmp_link _ _ _ _ q156 q11) q127) :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) _ _
       (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q136 q172 _ q208 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q209) :) :); have q212 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q211 :); have q217 := (fun (q50 : ¬Tropic.Promo q6 false q14 q15) => have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q50 :);
       have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q212 (Tropic.Pack.spot (Nat.pow 15 0)) q213 :); (Tropic.Lin.finish q6 q26 true q14 true (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q214) 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q215 :) :);
       have q218 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q217) :); have q219 := (Tropic.Step.cmp_link _ q36 _ _ q218 (Tropic.Step.cmp_link _ q36 _ _ q195 q35) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q49 q219 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.plus q6 q26 _ _ q111 _ (@Tropic.Mag.scaleLB q6 q26 _ q14 _
       (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl))) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q16 _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q202) q177 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q26 _ q36 q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q218
       (Tropic.Step.cmp_link _ q36 _ _ q195 q35) (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :)
     exact Classical.byContradiction q221)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
