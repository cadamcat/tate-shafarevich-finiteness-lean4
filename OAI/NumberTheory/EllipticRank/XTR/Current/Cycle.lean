-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Mask

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

abbrev Toss (n : ℕˢ) := Draw n Bit
abbrev Route (n : ℕˢ) (J : NSA.Obj.{0}) := Draw n J ×ᵢ Toss n

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty J]
variable (g : Net I J)

open scoped Classical

def walk (t : ℕˢ) (x : Draw n J) (y : Toss n) : HPerm I :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin (delta% ρ.2) → Bool)) × Type) × ((delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × (Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% ρ.1).2))) × ℕ) (fun ρ => Equiv.Perm (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (fun ρ => Nat.rec 1 (fun i p =>
    if h : i < (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) then p * if (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) ⟨i, h⟩ = false then 1 else (delta% (delta% (delta% ρ.1).1).2) ((delta% (delta% ρ.1).2)
    ⟨i, h⟩) else p) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin
    (delta% ρ.2) → Bool)) × Type) × ((delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ =>
    ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin (delta% ρ.2) → Bool)) × Type) × ((delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2)))
    (fun ρ => Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% ρ.1).2)) (Draw n J) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin (delta% ρ.2) → Bool)) × Type) (fun ρ =>
    (delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin (delta% ρ.2) → Bool)) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin (delta% ρ.2) → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty I) n) y) J) g) x) t) (HPerm I) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q53 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
         ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
         (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q10 :); have q52 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q5 (q12.run i)) → Bool) (q14 : Rep q12.stage y q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2
         (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run i)) q18 (Rep.reidx q3 q12) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q50 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q12.stage J q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q15
         (@Transfer.Prog.models_empty q12.stage) q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 (q12.run i) ≃ q2 (q12.run i)) q17 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q21 :); have q49 := (fun (q23 : Reidx q12.stage) (q24 : (i : ShelfModel.Sample) → q15 (q23.run i) → q2 (q12.run (q23.run i)) ≃ q2 (q12.run (q23.run i))) (q25 : Rep q23.stage g q24) =>
         have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q12.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q12) q23) :); have q27 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 (q12.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q27 :);
         have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15 (q23.run i)) q28 (Rep.reidx q16 q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q48 := (fun
         (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → Fin (q5 (q12.run (q23.run (q31.run i)))) → q15 (q23.run (q31.run i))) (q33 : Rep q31.stage x q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
         (fun i => q2 (q12.run (q23.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q23) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5
         (q12.run (q23.run (q31.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q23) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q13 (q23.run (q31.run i))) q37 (Rep.reidx
         (Rep.reidx q14 q23) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15 (q23.run (q31.run i))) q38 (Rep.reidx (Rep.reidx q16 q23) q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q24 (q31.run i)) q39 (@Rep.reidx _ _ _ g q24 q25 q31) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Draw n J) _ x _ q32 q40 q33 :);
         have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q23.run (q31.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q23) q31) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 ≃ ρ.2) _ _ q43 :); have q46 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31.stage t q34) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q34 q41 q35 :); have q45 := (@Transfer.Prog.fits q31.stage
         ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p =>
         if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Draw n J) (Transfer.Prog.push
         ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q4
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Type) q4 Transfer.Prog.empty I) n) y) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q23.run (q31.run i)))⟩, q5 (q12.run (q23.run (q31.run i)))⟩, q13 (q23.run (q31.run i))⟩, q15 (q23.run (q31.run i))⟩, q24
         (q31.run i)⟩, q32 i⟩, q34 i⟩) q42 q44 :); (Transfer.doneBase q31.stage _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℕ) q46 :) :); (Transfer.discharge _ _ (Draw n J) _ _ q30 q48 :) :);
         (Transfer.discharge _ _ (Net I J) _ _ q22 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) Type) q50 :) :); (Transfer.discharge _ _ (Toss n) _ _ q11 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :)
       exact Transfer.doneClose _ _ q57))

omit [Nonempty J] in
@[simp] theorem walk_zero (x : Draw n J) (y) : walk g 0 x y = 1 := by (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : ℕ}, ∀ (x9 : Fin x8 → Bool), ∀ {x10 : Type}, ∀ (x11 : x10 → x7 ≃ x7), ∀ (x12 : Fin x8 → x10), @Eq (x7 ≃ x7) (@Nat.rec (fun x =>
                                                                         Equiv.Perm x7) 1 (fun i p => if h : i < x8 then p * if x9 ⟨i, h⟩ = false then 1 else x11 (x12 ⟨i, h⟩) else p) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))
                                                                         (Equiv.refl x7) from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          let q4 := GermKit.U.standard Type
                                                                          have q91 := fun (q34 : ShelfModel.Stage) => have q89 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 I q35) => have q87 := (fun (q37 : ShelfModel.Sample → ℕ)
                                                                            (q38 : Rep q34 n q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q37 (@Transfer.Prog.models_empty q34) q38 :);
                                                                            have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin
                                                                            (q37 i)) (@Transfer.Prog.models_empty q34) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q41
                                                                            (@Transfer.tr_std q34 Type Bool) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q86 := (fun (q44 : Reidx q34)
                                                                            (q45 : (i : ShelfModel.Sample) → Fin (q37 (q44.run i)) → Bool) (q46 : Rep q44.stage y q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                                                                            (fun i => q35 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q36 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                                                                            (fun i => q35 (q44.run i)) q50 (Rep.reidx q36 q44) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q51 :); have q84 := (fun
                                                                            (q47 : ShelfModel.Sample → Type) (q48 : Rep q44.stage J q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q47
                                                                            (@Transfer.Prog.models_empty q44.stage) q48 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q35 (q44.run i) ≃ q35
                                                                            (q44.run i)) q49 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q83 := (fun (q55 : Reidx q44.stage)
                                                                            (q56 : (i : ShelfModel.Sample) → q47 (q55.run i) → q35 (q44.run (q55.run i)) ≃ q35 (q44.run (q55.run i))) (q57 : Rep q55.stage g q56) =>
                                                                            have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q37 (q44.run (q55.run i))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx
                                                                            (Rep.reidx q38 q44) q55) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                                            (HFin n) _ (fun i => Fin (q37 (q44.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Type) q4 _ J _ (fun i => q47 (q55.run i)) q60 (Rep.reidx q48 q55) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q82 := (fun
                                                                            (q63 : Reidx q55.stage) (q64 : (i : ShelfModel.Sample) → Fin (q37 (q44.run (q55.run (q63.run i)))) → q47 (q55.run (q63.run i))) (q65 : Rep q63.stage x q64) =>
                                                                            have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q44) q55) q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q35 (q44.run (q55.run
                                                                            (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) q68 :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx q38 q44) q55) q63 :);
                                                                            have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q37 (q44.run (q55.run (q63.run i)))) q69 q70 :);
                                                                            have q72 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q45 (q55.run (q63.run i))) q71 (Rep.reidx (Rep.reidx q46 q55) q63) :);
                                                                            have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q47 (q55.run (q63.run i))) q72 (Rep.reidx (Rep.reidx q48 q55) q63) :);
                                                                            have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q56 (q63.run i)) q73 (@Rep.reidx _ _ _ g q56 q57 q63) :);
                                                                            have q75 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Draw n J) _ x _ q64 q74 q65 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Type) q4 _ I _ (fun i => q35 (q44.run (q55.run (q63.run i)))) q69 q68 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q77 :);
                                                                            have q80 := (fun (q66 : ShelfModel.Sample → ℕ) (q67 : @Rep q63.stage (fixed ℕ) (fun i => ℕ) 0 q66) => have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ 0 _ q66 q75 q67 :); have q79 := (@Transfer.Prog.fits q63.stage
                                                                            ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ =>
                                                                            Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2
                                                                            ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
                                                                            ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ)
                                                                            (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ =>
                                                                            Fin ρ.1.1.1.2 → ρ.1.2) (Draw n J) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ =>
                                                                            ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q4 (Transfer.Prog.push
                                                                            ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) n) y) J) g) x) 0) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q35 (q44.run (q55.run
                                                                            (q63.run i)))⟩, q37 (q44.run (q55.run (q63.run i)))⟩, q45 (q55.run (q63.run i))⟩, q47 (q55.run (q63.run i))⟩, q56 (q63.run i)⟩, q64 i⟩, q66 i⟩) q76 q78 :);
                                                                            (Transfer.doneBase q63.stage _ q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63.stage Type ℕ) q80 :) :); (Transfer.discharge _ _
                                                                            (Draw n J) _ _ q62 q82 :) :); (Transfer.discharge _ _ (Net I J) _ _ q54 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage
                                                                            (Type 1) Type) q84 :) :); (Transfer.discharge _ _ (Toss n) _ _ q43 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℕ) q87 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q89 :)
                                                                          have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q111 := (fun (q5 : ShelfModel.Sample → ℕ)
                                                                            (q6 : Rep q1 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                                            have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
                                                                            (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :);
                                                                            have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q110 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q5
                                                                            (q12.run i)) → Bool) (q14 : Rep q12.stage y q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run i))
                                                                            (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run i)) q18
                                                                            (Rep.reidx q3 q12) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q108 := (fun (q15 : ShelfModel.Sample → Type)
                                                                            (q16 : Rep q12.stage J q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :);
                                                                            have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q2 (q12.run i) ≃ q2 (q12.run i)) q17 q20 :);
                                                                            have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q107 := (fun (q23 : Reidx q12.stage) (q24 : (i : ShelfModel.Sample) → q15
                                                                            (q23.run i) → q2 (q12.run (q23.run i)) ≃ q2 (q12.run (q23.run i))) (q25 : Rep q23.stage g q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ n _ (fun i => q5 (q12.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q12) q23) :);
                                                                            have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5
                                                                            (q12.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15
                                                                            (q23.run i)) q28 (Rep.reidx q16 q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q106 := (fun (q31 : Reidx q23.stage)
                                                                            (q32 : (i : ShelfModel.Sample) → Fin (q5 (q12.run (q23.run (q31.run i)))) → q15 (q23.run (q31.run i))) (q33 : Rep q31.stage x q32) =>
                                                                            have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q23.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx
                                                                            (Rep.reidx (Rep.reidx q3 q12) q23) q31) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q12.run (q23.run (q31.run i)))) q92
                                                                            (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q23) q31) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q13 (q23.run
                                                                            (q31.run i))) q93 (Rep.reidx (Rep.reidx q14 q23) q31) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q15 (q23.run (q31.run i))) q94
                                                                            (Rep.reidx (Rep.reidx q16 q23) q31) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q24
                                                                            (q31.run i)) q95 (@Rep.reidx _ _ _ g q24 q25 q31) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Draw n J) _ x _ q32 q96 q33 :);
                                                                            have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q97 (@Transfer.tr_std q31.stage ℕ 0) :);
                                                                            have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (@instOneElHPerm._proof_1 I) _ q92 :); have q104 : (∀ (q101 : ShelfModel.Sample), Nat.rec 1 (fun i p => if h : i < q5 (q12.run (q23.run
                                                                                                                     (q31.run q101))) then p * if q13 (q23.run (q31.run q101)) ⟨i, h⟩ = false then 1 else q24 (q31.run q101) (q32 q101
                                                                                                                     ⟨i, h⟩) else p) 0 = Equiv.refl (q2 (q12.run (q23.run (q31.run q101))))) := (fun (q101 : ShelfModel.Sample) =>
                                                                            let q102 := (q23.run (q31.run q101) :); (@q0 (q2 (q12.run q102)) (q5 (q12.run q102)) (q13 q102) (q15 q102) (q24 (q31.run q101)) (q32 q101) :) :);
                                                                            have q105 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (walk g 0 x y) _ _ _ q99 q100) q104 :); (Transfer.doneBase q31.stage _ q105 :) :); (Transfer.discharge _ _
                                                                            (Draw n J) _ _ q30 q106 :) :); (Transfer.discharge _ _ (Net I J) _ _ q22 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage
                                                                            (Type 1) Type) q108 :) :); (Transfer.discharge _ _ (Toss n) _ _ q11 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q111 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q113 :)
                                                                          exact Transfer.doneClose _ _ q115); clear n I J g walk_zero x y; intro I n y J g x); rfl

theorem walk_succ {t} (l : t < n) (x : Draw n J) (y : Toss n) :
    walk g (t+1) x y = walk g t x y * (if peek t y = std false then 1 else g (peek t x)) := by
  (suffices q0 : ∀ {x10 : ℕ}, ∀ {x11 : ℕ}, (x10 < x11) → ∀ {x13 : Type}, ∀ (x14 : Fin x11 → Bool), ∀ {x15 : Type}, ∀ (x16 : x15 → x13 ≃ x13), ∀ (x17 : Fin x11 → x15), ∀ (capture : Nonempty Bool), ∀ [x19 : Nonempty x15], @Eq (x13 ≃ x13)
     (@Nat.rec (fun x => Equiv.Perm x13) 1 (fun i p => if h : i < x11 then p * if x14 ⟨i, h⟩ = false then 1 else x16 (x17 ⟨i, h⟩) else p) (@HAdd.hAdd ℕ ℕ ℕ _ x10 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Equiv.trans x13 x13 x13 (@ite
     (x13 ≃ x13) ((if h : x10 < x11 then x14 ⟨x10, h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, x10⟩, x11⟩, x14⟩, capture⟩)) = false) (Classical.propDecidable ((if h : x10 < x11 then x14 ⟨x10, h⟩ else Classical.choice
     (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, x10⟩, x11⟩, x14⟩, capture⟩)) = false)) (Equiv.refl x13) (x16 (if h : x10 < x11 then x17 ⟨x10, h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, x15⟩, x10⟩, x11⟩, x17⟩, x19⟩)))) (Nat.rec 1
     (fun i p => if h : i < x11 then p * if x14 ⟨i, h⟩ = false then 1 else x16 (x17 ⟨i, h⟩) else p) x10)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := GermKit.U.standard Type
      let q41 := Draw n J
      have q42 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      let q83 := t + 1
      have q107 := fun (q49 : ShelfModel.Stage) => have q105 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 I q50) => have q103 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q49 n q52) => have q54 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q52 (@Transfer.Prog.models_empty q49) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i =>
        Fin (q52 i)) (@Transfer.Prog.models_empty q49) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q56 (@Transfer.tr_std q49 Type Bool) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q57 :); have q102 := (fun (q59 : Reidx q49) (q60 : (i : ShelfModel.Sample) → Fin (q52 (q59.run i)) → Bool) (q61 : Rep q59.stage y q60) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i =>
        q50 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q51 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q50 (q59.run i)) q65 (Rep.reidx q51 q59) :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q66 :); have q100 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q59.stage J q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q62
        (@Transfer.Prog.models_empty q59.stage) q63 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q50 (q59.run i) ≃ q50 (q59.run i)) q64 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q68 :); have q99 := (fun (q70 : Reidx q59.stage) (q71 : (i : ShelfModel.Sample) → q62 (q70.run i) → q50 (q59.run (q70.run i)) ≃ q50 (q59.run (q70.run i))) (q72 : Rep q70.stage g q71) =>
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q52 (q59.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q53 q59) q70) :); have q74 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q52 (q59.run (q70.run i)))) (@Transfer.Prog.models_empty q70.stage) q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q62 (q70.run i)) q75 (Rep.reidx q63 q70) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q98 := (fun
        (q78 : Reidx q70.stage) (q79 : (i : ShelfModel.Sample) → Fin (q52 (q59.run (q70.run (q78.run i)))) → q62 (q70.run (q78.run i))) (q80 : Rep q78.stage x q79) => have q84 := (Rep.reidx (Rep.reidx (Rep.reidx q51 q59) q70) q78 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q50 (q59.run (q70.run (q78.run i)))) (@Transfer.Prog.models_empty q78.stage) q84 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q53 q59) q70) q78 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q52 (q59.run (q70.run (q78.run i)))) q85 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q60
        (q70.run (q78.run i))) q87 (Rep.reidx (Rep.reidx q61 q70) q78) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q62 (q70.run (q78.run i))) q88 (Rep.reidx (Rep.reidx q63 q70) q78) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q71 (q78.run i)) q89 (@Rep.reidx _ _ _ g q71 q72 q78) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.1.2 → ρ.1.2) q41 _ x _ q79 q90 q80 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q50 (q59.run (q70.run (q78.run i)))) q85 q84 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q93 :); have q96 := (fun (q81 : ShelfModel.Sample → ℕ) (q82 : Rep q78.stage q83 q81) => have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q83 _ q81 q91 q82 :);
        have q95 := (@Transfer.Prog.fits q78.stage ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ =>
        Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q41 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q13
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) n) y) J) g) x) q83) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q50 (q59.run (q70.run (q78.run i)))⟩, q52 (q59.run (q70.run (q78.run i)))⟩, q60 (q70.run (q78.run i))⟩, q62 (q70.run (q78.run i))⟩, q71
        (q78.run i)⟩, q79 i⟩, q81 i⟩) q92 q94 :); (Transfer.doneBase q78.stage _ q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78.stage Type ℕ) q96 :) :); (Transfer.discharge _ _ q41 _ _ q77 q98 :) :);
        (Transfer.discharge _ _ (Net I J) _ _ q69 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage (Type 1) Type) q100 :) :); (Transfer.discharge _ _ (Toss n) _ _ q58 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q49 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q105 :)
      let q122 := peek t y
      let q123 := ieval g (peek t x)
      let q124 := if q122 = std false then 1 else q123
      have q125 := @ite_internal (HPerm I) (q122 = std false) (LinearOrder.toDecidableEq q122 (std false)) 1 q123
      have q126 := @icond._proof_1 (HPerm I) (truthData (q122 = std false)) 1 q123
      have q212 := fun (q155 : ShelfModel.Stage) => have q210 := (fun (q156 : ShelfModel.Sample → Type) (q157 : Rep q155 I q156) => have q208 := (fun (q158 : ShelfModel.Sample → ℕ) (q159 : Rep q155 n q158) =>
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q158 (@Transfer.Prog.models_empty q155) q159 :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q160 :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q158 i)) (@Transfer.Prog.models_empty q155) q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i =>
        Bool) q162 (@Transfer.tr_std q155 Type Bool) :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q163 :); have q207 := (fun (q165 : Reidx q155) (q166 : (i : ShelfModel.Sample) → Fin (q158 (q165.run i)) → Bool)
        (q167 : Rep q165.stage y q166) => have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q156 (q165.run i)) (@Transfer.Prog.models_empty q165.stage) (Rep.reidx q157 q165) :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q156 (q165.run i)) q171 (Rep.reidx q157 q165) :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q172 :); have q205 := (fun
        (q168 : ShelfModel.Sample → Type) (q169 : Rep q165.stage J q168) => have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q168 (@Transfer.Prog.models_empty q165.stage) q169 :); have q174 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ (HPerm I) _ (fun i => q156 (q165.run i) ≃ q156 (q165.run i)) q170 q173 :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q174 :); have q204 := (fun (q176 : Reidx q165.stage)
        (q177 : (i : ShelfModel.Sample) → q168 (q176.run i) → q156 (q165.run (q176.run i)) ≃ q156 (q165.run (q176.run i))) (q178 : Rep q176.stage g q177) => have q179 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q158 (q165.run (q176.run i))) (@Transfer.Prog.models_empty q176.stage) (Rep.reidx (Rep.reidx q159 q165) q176) :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q179 :); have q181 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q158 (q165.run (q176.run i)))) (@Transfer.Prog.models_empty q176.stage) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q168 (q176.run i)) q181
        (Rep.reidx q169 q176) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q182 :); have q203 := (fun (q184 : Reidx q176.stage) (q185 : (i : ShelfModel.Sample) → Fin (q158 (q165.run (q176.run
        (q184.run i)))) → q168 (q176.run (q184.run i))) (q186 : Rep q184.stage x q185) => have q189 := (Rep.reidx (Rep.reidx (Rep.reidx q157 q165) q176) q184 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i =>
        q156 (q165.run (q176.run (q184.run i)))) (@Transfer.Prog.models_empty q184.stage) q189 :); have q191 := (Rep.reidx (Rep.reidx (Rep.reidx q159 q165) q176) q184 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q158 (q165.run (q176.run (q184.run i)))) q190 q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q166 (q176.run (q184.run i))) q192 (Rep.reidx
        (Rep.reidx q167 q176) q184) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q168 (q176.run (q184.run i))) q193 (Rep.reidx (Rep.reidx q169 q176) q184) :); have q195 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q177 (q184.run i)) q194 (@Rep.reidx _ _ _ g q177 q178 q184) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q41 _ x _ q185 q195 q186 :);
        have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q156 (q165.run (q176.run (q184.run i)))) q190 q189 :); have q199 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q198 :); have q201 := (fun
        (q187 : ShelfModel.Sample → ℕ) (q188 : Rep q184.stage t q187) => have q197 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q187 q196 q188 :); have q200 := (@Transfer.Prog.fits q184.stage
        ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p =>
        if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q41 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q13
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) n) y) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q156 (q165.run (q176.run (q184.run i)))⟩, q158 (q165.run (q176.run (q184.run i)))⟩, q166 (q176.run (q184.run i))⟩, q168 (q176.run
        (q184.run i))⟩, q177 (q184.run i)⟩, q185 i⟩, q187 i⟩) q197 q199 :); (Transfer.doneBase q184.stage _ q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q184.stage Type ℕ) q201 :) :);
        (Transfer.discharge _ _ q41 _ _ q183 q203 :) :); (Transfer.discharge _ _ (Net I J) _ _ q175 q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165.stage (Type 1) Type) q205 :) :); (Transfer.discharge _ _
        (Toss n) _ _ q164 q207 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q155 Type ℕ) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q155 (Type 1) Type) q210 :)
      have q239 := fun (q1 : ShelfModel.Stage) => have q237 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q235 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q234 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q4
        (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) q16 (@Transfer.tr_std q9.stage Type Bool) :); have q18 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q232 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage I q11) => have q231 := (fun (q19 : Reidx q9.stage) (q20 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q19.run i))) → Bool)
        (q21 : Rep q19.stage y q20) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q11 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q12 q19) :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ I _ (fun i => q11 (q19.run i)) q25 (Rep.reidx q12 q19) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q26 :); have q229 := (fun (q22 : ShelfModel.Sample → Type)
        (q23 : Rep q19.stage J q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ q22 (@Transfer.Prog.models_empty q19.stage) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPerm I) _
        (fun i => q11 (q19.run i) ≃ q11 (q19.run i)) q24 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q228 := (fun (q30 : Reidx q19.stage) (q31 : (i : ShelfModel.Sample) → q22 (q30.run i) → q11
        (q19.run (q30.run i)) ≃ q11 (q19.run (q30.run i))) (q32 : Rep q30.stage g q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q19.run (q30.run i))))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q19) q30) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _
        (HFin n) _ (fun i => Fin (q4 (q9.run (q19.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q22 (q30.run i)) q35 (Rep.reidx q23 q30) :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q227 := (fun (q38 : Reidx q30.stage) (q39 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q19.run (q30.run (q38.run i))))) → q22 (q30.run (q38.run i)))
        (q40 : Rep q38.stage x q39) => have q43 := (Transfer.tr_nonempty _ _ (@Transfer.tr_std q38.stage Type Bool) :); have q108 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q19) q30) q38 :); have q116 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q19) q30) q38 :); have q225 := (fun (q44 : Reidx q38.stage) (q45 : ∀ (i : ShelfModel.Sample), Nonempty Bool) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q30) q38) q44 :); have q223 := (fun
        (q47 : Reidx q44.stage) (q48 : ∀ (i : ShelfModel.Sample), Nonempty (q22 (q30.run (q38.run (q44.run (q47.run i)))))) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q11 (q19.run (q30.run (q38.run
        (q44.run (q47.run i)))))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q108 q44) q47) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q19.run (q30.run (q38.run
        (q44.run (q47.run i))))))) q109 (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q19) q30) q38) q44) q47) :); have q111 := (Rep.reidx (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q20 q21 q30) q38) q44) q47 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q20 (q30.run (q38.run (q44.run (q47.run i))))) q110 q111 :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ J _ (fun i => q22 (q30.run (q38.run (q44.run (q47.run i))))) q112 (Rep.reidx q46 q47) :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q31 (q38.run (q44.run (q47.run i)))) q113 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q31 q32 q38) q44) q47) :); have q115 := (Transfer.Prog.models_push _
        (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q41 _ x _ (fun i => q39 (q44.run (q47.run i))) q114 (@Rep.reidx _ q41 _ x _ (@Rep.reidx _ q41 _ x q39 q40 q44) q47) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _
        (fun i => q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q116 q44) q47) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
        (fun i => 1) q117 (@Transfer.tr_std q47.stage ℕ 1) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q83 _
        (fun i => q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) + 1) q115 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q120 :); have q128 := (fun (q127 : ShelfModel.Sample) => q45
        (q47.run q127) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q47.stage) (@Transfer.tr_std q47.stage Type Bool) :); have q130 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))) q129 (Rep.reidx (Rep.reidx q116 q44) q47) :); have q131 := (Rep.reidx (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q9) q19) q30) q38) q44) q47 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))) q130 q131 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n Bit) _ y _ (fun i => q20 (q30.run (q38.run (q44.run (q47.run i))))) q132 q111 :); have q134 := (@Transfer.Prog.models_assumeProof q47.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.2) (Draw n Bit) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Bit) t) n) y) q42 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run i))))⟩) q128 q133 :);
        have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@peek._proof_2 n _ q42 t y) _ q134 :); have q136 := (Transfer.tr_eq _ _ q122 _ _ _ q135 (@Transfer.tr_std q47.stage Bool false) :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ (HPerm I) _ (fun i => q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q13 _ I _ _ q109 (Rep.reidx (Rep.reidx q108 q44) q47))) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q122 = std false)) _ (fun i => (if h : q2 (q9.run
        (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q20 (q30.run (q38.run (q44.run (q47.run i)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run
        (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q20 (q30.run
        (q38.run (q44.run (q47.run i))))⟩, q45 (q47.run i)⟩)) = false) q137 (Transfer.rep_truthData _ _ q136) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 I) _ q109 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HPerm I) _ 1 _ (fun i => Equiv.refl (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))))) q138 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ J _ (fun i => q22 (q30.run (q38.run (q44.run (q47.run i))))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q46 q47) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ I _ (fun i => q11 (q19.run
        (q30.run (q38.run (q44.run (q47.run i)))))) q109 (Rep.reidx (Rep.reidx q108 q44) q47) :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _
        (HPerm I) _ (fun i => q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) q141 q143 :); have q145 := (Rep.reidx (@Rep.reidx _ _ _ g _
        (@Rep.reidx _ _ _ g q31 q32 q38) q44) q47 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (HPerm I)) _ g _ (fun i => q31 (q38.run (q44.run (q47.run i)))) q144 q145 :);
        have q147 := (@Transfer.Prog.models_assumeProof q47.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2)) (fun ρ => Nonempty ρ.1.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)
        (fun ρ => Fin ρ.2 → ρ.1.1.2) q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty J) t) n) x) qi1 (fun i => ⟨⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run (q47.run i))))⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run
        (q47.run i))))))⟩, q39 (q44.run (q47.run i))⟩) q48 (@Transfer.Prog.models_push _ _ _ q41 _ x _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q141 (Rep.reidx
        (Rep.reidx q116 q44) q47)) q131) (@Rep.reidx _ q41 _ x _ (@Rep.reidx _ q41 _ x q39 q40 q44) q47)) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@peek._proof_2 n _ qi1 t x) _ q147 :);
        have q149 := (@Transfer.Prog.models_push q47.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr J (HPerm I))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty J) (HPerm I)) g) (peek t x) (fun i => ⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run
        (q47.run i))))⟩, q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))⟩, q31 (q38.run (q44.run (q47.run i)))⟩) (fun i => if h : q2 (q9.run (q19.run (q30.run (q38.run
        (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q39 (q44.run (q47.run i)) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1
        ⟨⟨⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run (q47.run i))))⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q39 (q44.run
        (q47.run i))⟩, q48 i⟩)) q146 q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (HPerm I) g (peek t x)) _ q149 :); have q151 := (@Transfer.Prog.models_push q47.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) (HPerm I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop)
        (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty (HPerm I)) (truthData (q122 = std false))) 1) q123 (fun i => ⟨⟨⟨PUnit.unit, q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))) ≃ q11 (q19.run
        (q30.run (q38.run (q44.run (q47.run i)))))⟩, (if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q20 (q30.run (q38.run (q44.run
        (q47.run i)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run
        (q30.run (q38.run (q44.run (q47.run i))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run i))))⟩, q45 (q47.run i)⟩)) = false⟩, Equiv.refl (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩) (fun i => q31 (q38.run (q44.run
        (q47.run i))) (if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q39 (q44.run (q47.run i)) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run
        (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run (q47.run i))))⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run
        (q44.run (q47.run i))))))⟩, q39 (q44.run (q47.run i))⟩, q48 i⟩))) q140 q150 :); have q152 := (Transfer.rep_rewrite _ _ _ q125 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q151) :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ I _ (fun i => q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) q142 (Rep.reidx (Rep.reidx q108 q44) q47) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv I I) _ q124 _ (fun
        (i : ShelfModel.Sample) => @ite (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) ((if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4
        (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q20 (q30.run (q38.run (q44.run (q47.run i)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1
        ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run i))))⟩, q45 (q47.run i)⟩)) = false)
        (Classical.propDecidable ((if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q20 (q30.run (q38.run (q44.run (q47.run i)))) ⟨q2 (q9.run
        (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run
        (q47.run i))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run i))))⟩, q45 (q47.run i)⟩)) = false)) (Equiv.refl (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))))) (q31 (q38.run (q44.run (q47.run i))) (if h : q2 (q9.run (q19.run
        (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q39 (q44.run (q47.run i)) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice
        (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run (q47.run i))))⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q39 (q44.run
        (q47.run i))⟩, q48 i⟩)))) q153 q152 :); have q213 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q212) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q115 (Rep.reidx (Rep.reidx q116 q44) q47)) :);
        have q214 := (@Transfer.Prog.models_push ((q47.stage : ShelfModel.Stage) :) ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (((fun ρ =>
        ρ.1.1.2 ≃ ρ.1.2) : ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2) → Type)) :) (((HEquiv I I) : Obj) :) (((Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2)
        (HEquiv I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty I) I) I) q124) : (Transfer.Prog.Env ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)))) :) (((walk g t x y) : (NSA.Obj.El (HPerm I))) :) (((fun (i : ShelfModel.Sample) =>
        @Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (⟨⟨⟨PUnit.unit, q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))⟩, q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))⟩, q11 (q19.run
        (q30.run (q38.run (q44.run (q47.run i)))))⟩) (@ite (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) ((if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run
        (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q20 (q30.run (q38.run (q44.run (q47.run i)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice
        (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run i))))⟩, q45
        (q47.run i)⟩)) = false) (Classical.propDecidable ((if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q20 (q30.run (q38.run (q44.run
        (q47.run i)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run
        (q30.run (q38.run (q44.run (q47.run i))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run i))))⟩, q45 (q47.run i)⟩)) = false)) (Equiv.refl (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i))))))) (q31 (q38.run (q44.run (q47.run i)))
        (if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then q39 (q44.run (q47.run i)) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run
        (q47.run i)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run (q47.run i))))⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run i))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run
        (q44.run (q47.run i))))))⟩, q39 (q44.run (q47.run i))⟩, q48 i⟩))))) : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2))) :) (((fun i => Nat.rec 1 (fun i_1 p => if h : i_1 < q4 (q9.run
        (q19.run (q30.run (q38.run (q44.run (q47.run i)))))) then p * if q20 (q30.run (q38.run (q44.run (q47.run i)))) ⟨i_1, h⟩ = false then 1 else q31 (q38.run (q44.run (q47.run i))) (q39 (q44.run (q47.run i)) ⟨i_1, h⟩) else p) (q2 (q9.run
        (q19.run (q30.run (q38.run (q44.run (q47.run i)))))))) : ((i : ShelfModel.Sample) → Equiv.Perm (q11 (q19.run (q30.run (q38.run (q44.run (q47.run i)))))))) :) q154 q213 :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hetrans._proof_1 I I I q124 (walk g t x y)) _ q214 :); have q216 := (Transfer.tr_eq _ _ (walk g q83 x y) (walk g t x y * q124) _ _ q121 q215 :);
        have q221 : (∀ (q217 : ShelfModel.Sample), @Eq (q11 (q19.run (q30.run (q38.run (q44.run (q47.run q217))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) (Nat.rec 1 (fun i p => if h : i < q4 (q9.run (q19.run (q30.run
          (q38.run (q44.run (q47.run q217)))))) then p * if q20 (q30.run (q38.run (q44.run (q47.run q217)))) ⟨i, h⟩ = false then 1 else q31 (q38.run (q44.run (q47.run q217))) (q39 (q44.run (q47.run q217)) ⟨i, h⟩) else p) (q2 (q9.run
          (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) + 1)) (@Equiv.trans (q11 (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) (q11 (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) (q11 (q19.run (q30.run (q38.run
          (q44.run (q47.run q217)))))) (@ite (q11 (q19.run (q30.run (q38.run (q44.run (q47.run q217))))) ≃ q11 (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) ((if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run
          (q47.run q217)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) then q20 (q30.run (q38.run (q44.run (q47.run q217)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run
          (q47.run q217)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217))))))⟩, q20
          (q30.run (q38.run (q44.run (q47.run q217))))⟩, q45 (q47.run q217)⟩)) = false) (Classical.propDecidable ((if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run
          (q47.run q217)))))) then q20 (q30.run (q38.run (q44.run (q47.run q217)))) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, Bool⟩, q2 (q9.run (q19.run
          (q30.run (q38.run (q44.run (q47.run q217))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217))))))⟩, q20 (q30.run (q38.run (q44.run (q47.run q217))))⟩, q45 (q47.run q217)⟩)) = false)) (Equiv.refl (q11 (q19.run
          (q30.run (q38.run (q44.run (q47.run q217))))))) (q31 (q38.run (q44.run (q47.run q217))) (if h : q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) < q4 (q9.run (q19.run (q30.run (q38.run (q44.run
          (q47.run q217)))))) then q39 (q44.run (q47.run q217)) ⟨q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))), h⟩ else Classical.choice (peek._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q22 (q30.run (q38.run (q44.run
          (q47.run q217))))⟩, q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217))))))⟩, q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217))))))⟩, q39 (q44.run (q47.run q217))⟩, q48 q217⟩)))) (Nat.rec 1 (fun i p =>
          if h : i < q4 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))) then p * if q20 (q30.run (q38.run (q44.run (q47.run q217)))) ⟨i, h⟩ = false then 1 else q31 (q38.run (q44.run (q47.run q217))) (q39 (q44.run
          (q47.run q217)) ⟨i, h⟩) else p) (q2 (q9.run (q19.run (q30.run (q38.run (q44.run (q47.run q217)))))))))) := (fun (q217 : ShelfModel.Sample) => let q218 := (q38.run (q44.run (q47.run q217)) :); let q219 := (q19.run
        (q30.run q218) :); (@q0 _ _ (q10 q219) (q11 q219) (q20 (q30.run q218)) _ (q31 q218) (q39 (q44.run (q47.run q217))) (q45 (q47.run q217)) (q48 q217) :) :); (Transfer.doneBase q47.stage _ (Transfer.finish _ _ q216 q221) :) :);
        (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_nonempty _ _ q46) q223 :) :); (Transfer.dischargeProof _ _ _ (id q42) _ q43 q225 :) :); (Transfer.discharge _ _ q41 _ _ q37 q227 :) :); (Transfer.discharge _ _
        (Net I J) _ _ q29 q228 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage (Type 1) Type) q229 :) :); (Transfer.discharge _ _ (Toss n) _ _ q18 q231 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q9.stage (Type 1) Type) q232 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q234 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q235 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q237 :)
      exact Transfer.doneClose _ _ q239); rename_i qc0; clear n I J qc0 g walk_succ t l x y; intro t n l I y J g x capture _)
  rw [show t + ((1:ℕ):ℕ) = t.succ from rfl]
  simp only [dif_pos l]
  rfl

omit [Nonempty J] in
theorem walk_wipe (t) (x : Draw n J) (y : Toss n) :
    walk g t x (wipe t y) = walk g t x y := by
  suffices ∀ u, t ≤ u → walk g t x (wipe u y) = walk g t x y from this _ le_rfl
  (suffices q0 : ∀ (t : ℕ) {I : Type} {n : ℕ} (y : Fin n → Bool) (capture : Nonempty Bool) {J : Type} (g : J → I ≃ I) (x : Fin n → J) (u : ℕ), t ≤ u → Eq (α := I ≃ I) (Nat.rec (motive := fun (x : ℕ) => Equiv.Perm I) (OfNat.ofNat
     (nat_lit 1)) (fun (i : ℕ) (p : Equiv.Perm I) => if h : i < n then p * if (fun (i : Fin n) => if i.val < u then y i else Classical.choice (wipe._proof_1 (⟨Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) =>
     Fin ρ.1.1.2 → ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
     ℕ) PUnit.unit n) Bool) u) y, capture⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }))) (⟨i, h⟩ : Fin n) = false then OfNat.ofNat (nat_lit 1) else g (x
     (⟨i, h⟩ : Fin n)) else p) t : Equiv.Perm I) (Nat.rec (motive := fun (x : ℕ) => Equiv.Perm I) (OfNat.ofNat (nat_lit 1)) (fun (i : ℕ) (p : Equiv.Perm I) => if h : i < n then p * if y (⟨i, h⟩ : Fin n) = false then OfNat.ofNat
     (nat_lit 1) else g (x (⟨i, h⟩ : Fin n)) else p) t : Equiv.Perm I) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      have q17 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      let q40 := Draw n J
      have q182 := fun (q125 : ShelfModel.Stage) => have q180 := (fun (q126 : ShelfModel.Sample → Type) (q127 : Rep q125 I q126) => have q178 := (fun (q128 : ShelfModel.Sample → ℕ) (q129 : Rep q125 n q128) =>
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q128 (@Transfer.Prog.models_empty q125) q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q130 :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q128 i)) (@Transfer.Prog.models_empty q125) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q132
        (@Transfer.tr_std q125 Type Bool) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q133 :); have q177 := (fun (q135 : Reidx q125) (q136 : (i : ShelfModel.Sample) → Fin (q128 (q135.run i)) → Bool)
        (q137 : Rep q135.stage y q136) => have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q126 (q135.run i)) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx q127 q135) :);
        have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q126 (q135.run i)) q141 (Rep.reidx q127 q135) :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q142 :); have q175 := (fun
        (q138 : ShelfModel.Sample → Type) (q139 : Rep q135.stage J q138) => have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q138 (@Transfer.Prog.models_empty q135.stage) q139 :); have q144 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q126 (q135.run i) ≃ q126 (q135.run i)) q140 q143 :); have q145 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q144 :); have q174 := (fun (q146 : Reidx q135.stage)
        (q147 : (i : ShelfModel.Sample) → q138 (q146.run i) → q126 (q135.run (q146.run i)) ≃ q126 (q135.run (q146.run i))) (q148 : Rep q146.stage g q147) => have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q128 (q135.run (q146.run i))) (@Transfer.Prog.models_empty q146.stage) (Rep.reidx (Rep.reidx q129 q135) q146) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q128 (q135.run (q146.run i)))) (@Transfer.Prog.models_empty q146.stage) q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q138 (q146.run i)) q151
        (Rep.reidx q139 q146) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q152 :); have q173 := (fun (q154 : Reidx q146.stage) (q155 : (i : ShelfModel.Sample) → Fin (q128 (q135.run (q146.run
        (q154.run i)))) → q138 (q146.run (q154.run i))) (q156 : Rep q154.stage x q155) => have q159 := (Rep.reidx (Rep.reidx (Rep.reidx q127 q135) q146) q154 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i =>
        q126 (q135.run (q146.run (q154.run i)))) (@Transfer.Prog.models_empty q154.stage) q159 :); have q161 := (Rep.reidx (Rep.reidx (Rep.reidx q129 q135) q146) q154 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q128 (q135.run (q146.run (q154.run i)))) q160 q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q136 (q146.run (q154.run i))) q162 (Rep.reidx
        (Rep.reidx q137 q146) q154) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q138 (q146.run (q154.run i))) q163 (Rep.reidx (Rep.reidx q139 q146) q154) :); have q165 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q147 (q154.run i)) q164 (@Rep.reidx _ _ _ g q147 q148 q154) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q40 _ x _ q155 q165 q156 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q126 (q135.run (q146.run (q154.run i)))) q160 q159 :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q168 :); have q171 := (fun
        (q157 : ShelfModel.Sample → ℕ) (q158 : Rep q154.stage t q157) => have q167 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q157 q166 q158 :); have q170 := (@Transfer.Prog.fits q154.stage
        ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p =>
        if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q40 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q6
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty I) n) y) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q126 (q135.run (q146.run (q154.run i)))⟩, q128 (q135.run (q146.run (q154.run i)))⟩, q136 (q146.run (q154.run i))⟩, q138 (q146.run
        (q154.run i))⟩, q147 (q154.run i)⟩, q155 i⟩, q157 i⟩) q167 q169 :); (Transfer.doneBase q154.stage _ q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154.stage Type ℕ) q171 :) :);
        (Transfer.discharge _ _ q40 _ _ q153 q173 :) :); (Transfer.discharge _ _ (Net I J) _ _ q145 q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q135.stage (Type 1) Type) q175 :) :); (Transfer.discharge _ _
        (Toss n) _ _ q134 q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 Type ℕ) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 (Type 1) Type) q180 :)
      have q211 := fun (q1 : ShelfModel.Stage) => have q209 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q207 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q205 := (fun (q7 : ShelfModel.Sample → ℕ)
        (q8 : Rep q1 n q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q11
        (@Transfer.tr_std q1 Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q204 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q7 (q14.run i)) → Bool)
        (q16 : Rep q14.stage y q15) => have q18 := (Transfer.tr_nonempty _ _ (@Transfer.tr_std q14.stage Type Bool) :); have q202 := (fun (q19 : Reidx q14.stage) (q20 : ∀ (i : ShelfModel.Sample), Nonempty Bool) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q14.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q5 q14) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ I _ (fun i => q4 (q14.run (q19.run i))) q24 (Rep.reidx (Rep.reidx q5 q14) q19) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q25 :); have q200 := (fun (q21 : ShelfModel.Sample → Type)
        (q22 : Rep q19.stage J q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q21 (@Transfer.Prog.models_empty q19.stage) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i =>
        q4 (q14.run (q19.run i)) ≃ q4 (q14.run (q19.run i))) q23 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q199 := (fun (q29 : Reidx q19.stage) (q30 : (i : ShelfModel.Sample) → q21
        (q29.run i) → q4 (q14.run (q19.run (q29.run i))) ≃ q4 (q14.run (q19.run (q29.run i)))) (q31 : Rep q29.stage g q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q14.run (q19.run
        (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q14) q19) q29) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q7 (q14.run (q19.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q21 (q29.run i)) q34
        (Rep.reidx q22 q29) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q198 := (fun (q37 : Reidx q29.stage) (q38 : (i : ShelfModel.Sample) → Fin (q7 (q14.run (q19.run (q29.run (q37.run i))))) → q21
        (q29.run (q37.run i))) (q39 : Rep q37.stage x q38) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q19) q29) q37 :); have q190 := (fun (q41 : NSA.Obj.El (fixed ℕ)) (q42 : Reidx q37.stage)
        (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q42.stage q41 q43) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q14.run (q19.run (q29.run (q37.run (q42.run i))))))
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q45 q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ q43 q46 q44 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :);
        have q106 := (fun (q49 : ShelfModel.Stage) => have q104 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 I q50) => have q102 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q49 n q52) =>
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q52 (@Transfer.Prog.models_empty q49) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q52 i)) (@Transfer.Prog.models_empty q49) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q56 (@Transfer.tr_std q49 Type Bool) :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q101 := (fun (q59 : Reidx q49) (q60 : (i : ShelfModel.Sample) → Fin (q52 (q59.run i)) → Bool) (q61 : Rep q59.stage (wipe q41 y) q60) =>
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q50 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q51 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i =>
        q50 (q59.run i)) q65 (Rep.reidx q51 q59) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q66 :); have q99 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q59.stage J q62) =>
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q62 (@Transfer.Prog.models_empty q59.stage) q63 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q50 (q59.run i) ≃ q50
        (q59.run i)) q64 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q98 := (fun (q70 : Reidx q59.stage) (q71 : (i : ShelfModel.Sample) → q62 (q70.run i) → q50 (q59.run (q70.run i)) ≃ q50
        (q59.run (q70.run i))) (q72 : Rep q70.stage g q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q52 (q59.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx
        (Rep.reidx q53 q59) q70) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q52 (q59.run (q70.run i))))
        (@Transfer.Prog.models_empty q70.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q62 (q70.run i)) q75 (Rep.reidx q63 q70) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q76 :); have q97 := (fun (q78 : Reidx q70.stage) (q79 : (i : ShelfModel.Sample) → Fin (q52 (q59.run (q70.run (q78.run i)))) → q62 (q70.run (q78.run i))) (q80 : Rep q78.stage x q79) => have q83 := (Rep.reidx
        (Rep.reidx (Rep.reidx q51 q59) q70) q78 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q50 (q59.run (q70.run (q78.run i)))) (@Transfer.Prog.models_empty q78.stage) q83 :); have q85 := (Rep.reidx
        (Rep.reidx (Rep.reidx q53 q59) q70) q78 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q52 (q59.run (q70.run (q78.run i)))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2 → Bool) (Toss n) _ (wipe q41 y) _ (fun i => q60 (q70.run (q78.run i))) q86 (Rep.reidx (Rep.reidx q61 q70) q78) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q62 (q70.run (q78.run i))) q87
        (Rep.reidx (Rep.reidx q63 q70) q78) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q71 (q78.run i)) q88 (@Rep.reidx _ _ _ g q71 q72 q78) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q40 _ x _ q79 q89 q80 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q50 (q59.run (q70.run (q78.run i)))) q84 q83 :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q92 :); have q95 := (fun (q81 : ShelfModel.Sample → ℕ) (q82 : Rep q78.stage t q81) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ t _ q81 q90 q82 :); have q94 := (@Transfer.Prog.fits q78.stage ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ)
        (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q40 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q6
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) n)
        (wipe q41 y)) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q50 (q59.run (q70.run (q78.run i)))⟩, q52 (q59.run (q70.run (q78.run i)))⟩, q60 (q70.run (q78.run i))⟩, q62 (q70.run (q78.run i))⟩, q71
        (q78.run i)⟩, q79 i⟩, q81 i⟩) q91 q93 :); (Transfer.doneBase q78.stage _ q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78.stage Type ℕ) q95 :) :); (Transfer.discharge _ _ q40 _ _ q77 q97 :) :);
        (Transfer.discharge _ _ (Net I J) _ _ q69 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage (Type 1) Type) q99 :) :); (Transfer.discharge _ _ (Toss n) _ _ q58 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q49 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q104 :) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q14.run (q19.run (q29.run
        (q37.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (Rep.reidx (Rep.reidx q5 q14) q19) q29) q37) q42) :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q14.run (q19.run (q29.run (q37.run (q42.run i)))))) q107 (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q14) q19) q29) q37) q42) :); have q110 := (fun
        (q109 : ShelfModel.Sample) => q20 (q29.run (q37.run (q42.run q109))) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q14.run (q19.run (q29.run (q37.run (q42.run i))))))
        (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q14) q19) q29) q37) q42) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i =>
        Bool) q111 (@Transfer.tr_std q42.stage Type Bool) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ q43 q112 q44 :); have q114 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y q15 q16 q19) q29) q37) q42 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw n Bit) _ y _ (fun i => q15 (q19.run (q29.run (q37.run (q42.run i))))) q113 q114 :);
        have q116 := (@Transfer.Prog.models_assumeProof q42.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2)) (fun ρ => Nonempty ρ.1.1.2) _ (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
        (fun ρ => Fin ρ.1.1.2 → ρ.1.2) (Draw n Bit) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty n) Bit) q41) y) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q7 (q14.run (q19.run (q29.run (q37.run (q42.run i)))))⟩, Bool⟩, q43 i⟩, q15 (q19.run (q29.run (q37.run (q42.run i))))⟩) q110 q115 :);
        have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@wipe._proof_2 n _ q17 q41 y) _ q116 :); have q118 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) n) (wipe q41 y) (fun i => ⟨⟨PUnit.unit, q4 (q14.run (q19.run (q29.run (q37.run (q42.run i)))))⟩, q7 (q14.run
        (q19.run (q29.run (q37.run (q42.run i)))))⟩) (fun i i_1 => if i_1.val < q43 i then q15 (q19.run (q29.run (q37.run (q42.run i)))) i_1 else Classical.choice (wipe._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q7 (q14.run (q19.run (q29.run (q37.run
        (q42.run i)))))⟩, Bool⟩, q43 i⟩, q15 (q19.run (q29.run (q37.run (q42.run i))))⟩, q20 (q29.run (q37.run (q42.run i)))⟩)) q108 q117 :); have q119 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q29) q37) q42 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q21 (q29.run (q37.run (q42.run i)))) q118 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _
        (fun i => q30 (q37.run (q42.run i))) q120 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q30 q31 q37) q42) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q40 _ x _ (fun i => q38 (q42.run i)) q121
        (@Rep.reidx _ q40 _ x q38 q39 q42) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q14.run (q19.run (q29.run (q37.run (q42.run i)))))) q122 (Rep.reidx q45 q42) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q123 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ y _ (fun i => q15 (q19.run (q29.run (q37.run
        (q42.run i))))) q108 q114 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q21 (q29.run (q37.run (q42.run i)))) q183 q119 :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net I J) _ g _ (fun i => q30 (q37.run (q42.run i))) q184 (Rep.reidx (@Rep.reidx _ _ _ g q30 q31 q37) q42) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q40 _ x _
        (fun i => q38 (q42.run i)) q185 (Rep.reidx q39 q42) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q14.run (q19.run (q29.run (q37.run (q42.run i)))))) q186 (Rep.reidx q45 q42) :);
        have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q182) _ q187 :); have q189 := (Transfer.tr_eq _ _ (walk g t x (wipe q41 y)) (walk g t x y) _ _ q124 q188 :); (Transfer.tr_arrow _ _ _ _ q48 q189 :) :);
        have q191 := (@Transfer.tr_all q37.stage (fixed ℕ) (fun i => ℕ) (fun u => t ≤ u → walk g t x (wipe u y) = walk g t x y) (fun (i : ShelfModel.Sample) (u : ℕ) => q2 (q14.run (q19.run (q29.run (q37.run i)))) ≤ u → Eq (α := q4 (q14.run
        (q19.run (q29.run (q37.run i)))) ≃ q4 (q14.run (q19.run (q29.run (q37.run i))))) (Nat.rec (motive := fun (x : ℕ) => Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run i)))))) (OfNat.ofNat (nat_lit 1)) (fun (i_1 : ℕ) (p : Equiv.Perm
        (q4 (q14.run (q19.run (q29.run (q37.run i)))))) => if h : i_1 < q7 (q14.run (q19.run (q29.run (q37.run i)))) then p * if (if (⟨i_1, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run i)))))).val < u then q15 (q19.run (q29.run
        (q37.run i))) (⟨i_1, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run i)))))) else Classical.choice (wipe._proof_1 (⟨Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin ρ.1.1.2 → ρ.1.2) (Sigma.mk (β := fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q7 (q14.run (q19.run (q29.run (q37.run i)))))) Bool) u) (q15 (q19.run (q29.run
        (q37.run i)))), q20 (q29.run (q37.run i))⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }))) = false then OfNat.ofNat (nat_lit 1) else q30 (q37.run i) (q38 i (⟨i_1, h⟩ : Fin
        (q7 (q14.run (q19.run (q29.run (q37.run i))))))) else p) (q2 (q14.run (q19.run (q29.run (q37.run i))))) : Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run i)))))) (Nat.rec (motive := fun (x : ℕ) => Equiv.Perm (q4 (q14.run (q19.run
        (q29.run (q37.run i)))))) (OfNat.ofNat (nat_lit 1)) (fun (i_1 : ℕ) (p : Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run i)))))) => if h : i_1 < q7 (q14.run (q19.run (q29.run (q37.run i)))) then p * if q15 (q19.run (q29.run
        (q37.run i))) (⟨i_1, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run i)))))) = false then OfNat.ofNat (nat_lit 1) else q30 (q37.run i) (q38 i (⟨i_1, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run i))))))) else p) (q2 (q14.run
        (q19.run (q29.run (q37.run i))))) : Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run i))))))) (@Transfer.tr_std q37.stage Type ℕ) q190 :);
        have q196 : (∀ (q192 : ShelfModel.Sample) (u : ℕ), q2 (q14.run (q19.run (q29.run (q37.run q192)))) ≤ u → Eq (α := q4 (q14.run (q19.run (q29.run (q37.run q192)))) ≃ q4 (q14.run (q19.run (q29.run (q37.run q192))))) (Nat.rec
          (motive := fun (x : ℕ) => Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run q192)))))) (OfNat.ofNat (nat_lit 1)) (fun (i : ℕ) (p : Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run q192)))))) => if h : i < q7 (q14.run (q19.run
          (q29.run (q37.run q192)))) then p * if (fun (i : Fin (q7 (q14.run (q19.run (q29.run (q37.run q192)))))) => if i.val < u then q15 (q19.run (q29.run (q37.run q192))) i else Classical.choice (wipe._proof_1 (⟨Sigma.mk (β := fun
          (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) => Fin ρ.1.1.2 → ρ.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q7 (q14.run (q19.run (q29.run (q37.run q192)))))) Bool) u) (q15 (q19.run (q29.run (q37.run q192)))), q20 (q29.run
          (q37.run q192))⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 → ρ.1.2) // Nonempty ρ.1.1.2 }))) (⟨i, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run q192)))))) = false then OfNat.ofNat
          (nat_lit 1) else q30 (q37.run q192) (q38 q192 (⟨i, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run q192))))))) else p) (q2 (q14.run (q19.run (q29.run (q37.run q192))))) : Equiv.Perm (q4 (q14.run (q19.run (q29.run
          (q37.run q192)))))) (Nat.rec (motive := fun (x : ℕ) => Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run q192)))))) (OfNat.ofNat (nat_lit 1)) (fun (i : ℕ) (p : Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run q192)))))) =>
          if h : i < q7 (q14.run (q19.run (q29.run (q37.run q192)))) then p * if q15 (q19.run (q29.run (q37.run q192))) (⟨i, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run q192)))))) = false then OfNat.ofNat (nat_lit 1) else q30
          (q37.run q192) (q38 q192 (⟨i, h⟩ : Fin (q7 (q14.run (q19.run (q29.run (q37.run q192))))))) else p) (q2 (q14.run (q19.run (q29.run (q37.run q192))))) : Equiv.Perm (q4 (q14.run (q19.run (q29.run (q37.run q192))))))) := (fun
        (q192 : ShelfModel.Sample) => let q193 := (q29.run (q37.run q192) :); let q194 := (q14.run (q19.run q193) :); (@q0 (q2 q194) (q4 q194) (q7 q194) (q15 (q19.run q193)) (q20 q193) (q21 q193) (q30 (q37.run q192)) (q38 q192) :) :);
        (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q191 q196) :) :); (Transfer.discharge _ _ q40 _ _ q36 q198 :) :); (Transfer.discharge _ _ (Net I J) _ _ q28 q199 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q19.stage (Type 1) Type) q200 :) :); (Transfer.dischargeProof _ _ _ (id q17) _ q18 q202 :) :); (Transfer.discharge _ _ (Toss n) _ _ q13 q204 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q207 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q209 :)
      exact Transfer.doneClose _ _ q211); clear n I J g walk_wipe t x y; intro t I n y capture J g x)
  intro u l
  induction t with
  | zero => rfl
  | succ t ih => simp only; rw [ih (by omega)]; simp [show t < u from l]

theorem walk_mean [Testable (Toss n)] {t} (l : t < n) (x : Draw n J) (i : I)
    (f : I → G.R) (lf : Legal f) :
    ravg (fun y => f (walk g (t+1) x y i)) =
    (ravg (fun y => f (walk g t x y i)) +
      ravg (fun y => f (walk g t x y (g (peek t x) i)))) / 2 := by
  simp only [walk_succ g l]
  rw [refresh (lf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (Draw n Bit)) (β := fun i x => NSA.Obj.El Bit → Scale.R G) fun J_1 r x_1 a => plot_fun (α := fun i => NSA.Obj.El Bit) (β := fun i x => Scale.R G) fun J_2 r x_2 a =>
                          Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Scale.R G) (lf J_2) (x := fun i_1 => HEquiv.eval (walk g t x (x_1 (ieval r i_1)) * if x_2 i_1 = std false then 1 else ieval g (peek t x)) i)
                          (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans (β := ρ.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) I) J_2) (plot_ite (α := fun i => NSA.Obj.El (HPerm I)) (c := fun i => x_2 i = std false) (Plot.app (α := fun i => NSA.Obj.El Bit) (β := fun i x => Prop) (f := fun i y => x_2 i = y)
    (Plot.app (α := fun i => NSA.Obj.El Bit) (β := fun i x => NSA.Obj.El Bit → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El x → NSA.Obj.El x → Prop) (f := fun x A x_3 y => x_3 = y)
    (legal_internal_eq J_2) (legal_auto Bit J_2)) (x := x_2) ‹Plot (α := fun i => NSA.Obj.El Bit) (S := internalSpace Dyn) x_2›) (legal_auto (std false) J_2)) (legal_auto 1 J_2) (legal_auto (ieval g (peek t x)) J_2)))
    (Transfer.Prog.plot_read ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec
    (motive := fun x => Equiv.Perm ρ.1.1.1.1.1.1.2) 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2) = false then 1 else ρ.1.1.2 (ρ.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2)) else p) ρ.2)
    (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
    ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push
      ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) n) J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (Draw n Bit)) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El
      (Draw n Bit)) ‹Plot (α := fun i => NSA.Obj.El (Draw n Bit)) (S := internalSpace Dyn) x_1› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2)))) (legal_auto J J_2))
      (legal_auto g J_2)) (legal_auto x J_2)) (legal_auto t J_2)))))) (legal_auto i J_2)))) l (fun y b => f ((walk g t x y *
    (if b = std false then 1 else g (peek t x))) i)) (by simp [walk_wipe])]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Draw n Bit)), (ravg fun b => f (HEquiv.eval (walk g t x i_1 * if b = std false then 1 else ieval g (peek t x)) i)) = (f (HEquiv.eval (walk g t x i_1) i) + f (HEquiv.eval (walk g t x i_1) (HEquiv.eval
     (ieval g (peek t x)) i))) / 2 from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Draw n Bit
      let q5 := internalSpace Dyn
      let q6 := GermKit.U.standard Type
      have q9 := @Scale.instSmallFixedOfFinite ⊥ _ Bool.instFinite
      have q13 := @instHFiniteOfTestable _ (@Scale.instTestableOfSmallBot _ q9)
      have q17 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      let q25 := ieval g (peek t x)
      have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) I
      have q33 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)))
      let q66 := Net I J
      let q75 := Draw n J
      let q89 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) n
      have q104 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × ℕ)))
      let q117 := Space.witness q5
      have q119 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q7 := (Plot.app (@legal_ravg G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q6) Bit q1) :); have q10 := (fun (q8 : NSA.Obj.El q1.obj) =>
        @Scale.instTestableOfSmallBot _ q9 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q7 q10 (plot_proof q10) :); have q14 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => q13) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun
        (q12 : NSA.Obj.El q1.obj) => q13) q14 :); have q18 := (plot_proof (fun (q16 : NSA.Obj.El q1.obj) => q17) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q15 (fun (q16 : NSA.Obj.El q1.obj) => q17) q18 :); have q116 := (fun (q20 : Probe)
        (q21 : NSA.Obj.El (Arr q20.obj q1.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El Bit) (q23 : Plot q22) => have q27 := (fun (q24 : NSA.Obj.El q20.obj) => @HEquiv.eval._proof_1 I I (walk g t x (q2
        (ieval q21 q24)) * if q22 q24 = std false then 1 else q25) i :); have q32 := (fun (q30 : NSA.Obj.El q20.obj) => @hetrans._proof_1 I I I (if q22 q30 = std false then 1 else q25) (walk g t x (q2 (ieval q21 q30))) :);
        have q34 := (@legal_auto _ _ _ q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 q29 I) q20 :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl q6) Bit q20 :); have q36 := (Plot.app (Plot.app
        (legal_internal_eq q20) q35) q23 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Bool)) (std false) q20 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm I)) 1 q20 :); have q39 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (HPerm I)) q25 q20 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q34 (plot_ite (Plot.app q36 q37) q38 q39) :); have q103 := (fun (q41 : NSA.Obj.El q20.obj) => have q102 := (fun
        (q42 : ShelfModel.Stage) => have q100 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 I q43) => have q98 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q42 n q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q45 (@Transfer.Prog.models_empty q42) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q45 i))
        (@Transfer.Prog.models_empty q42) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q49 (@Transfer.tr_std q42 Type Bool) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q50 :); have q97 := (fun (q52 : Reidx q42) (q53 : (i : ShelfModel.Sample) → Fin (q45 (q52.run i)) → Bool) (q54 : Rep q52.stage (q2 (ieval q21 q41)) q53) => have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ I _ (fun i => q43 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q44 q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q43 (q52.run i)) q58 (Rep.reidx q44 q52) :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q59 :); have q95 := (fun (q55 : ShelfModel.Sample → Type) (q56 : Rep q52.stage J q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q55
        (@Transfer.Prog.models_empty q52.stage) q56 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q43 (q52.run i) ≃ q43 (q52.run i)) q57 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q61 :); have q94 := (fun (q63 : Reidx q52.stage) (q64 : (i : ShelfModel.Sample) → q55 (q63.run i) → q43 (q52.run (q63.run i)) ≃ q43 (q52.run (q63.run i))) (q65 : Rep q63.stage g q64) =>
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q45 (q52.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q46 q52) q63) :); have q68 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q45 (q52.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) q68 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q55 (q63.run i)) q69 (Rep.reidx q56 q63) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q93 := (fun
        (q72 : Reidx q63.stage) (q73 : (i : ShelfModel.Sample) → Fin (q45 (q52.run (q63.run (q72.run i)))) → q55 (q63.run (q72.run i))) (q74 : Rep q72.stage x q73) => have q78 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q52) q63) q72 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q43 (q52.run (q63.run (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q78 :); have q80 := (Rep.reidx (Rep.reidx (Rep.reidx q46 q52) q63) q72 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q45 (q52.run (q63.run (q72.run i)))) q79 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ (q2 (ieval q21 q41)) _
        (fun i => q53 (q63.run (q72.run i))) q81 (Rep.reidx (Rep.reidx q54 q63) q72) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q55 (q63.run (q72.run i))) q82 (Rep.reidx (Rep.reidx q56 q63) q72) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q66 _ g _ (fun i => q64 (q72.run i)) q83 (@Rep.reidx _ q66 _ g q64 q65 q72) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.1.2 → ρ.1.2) q75 _ x _ q73 q84 q74 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q43 (q52.run (q63.run (q72.run i)))) q79 q78 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q87 :); have q91 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q72.stage t q76) => have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q76 q85 q77 :); have q90 := (@Transfer.Prog.fits q72.stage
        ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p =>
        if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q75 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q66 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q6
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) q89 (q2 (ieval q21 q41))) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q43 (q52.run (q63.run (q72.run i)))⟩, q45 (q52.run (q63.run
        (q72.run i)))⟩, q53 (q63.run (q72.run i))⟩, q55 (q63.run (q72.run i))⟩, q64 (q72.run i)⟩, q73 i⟩, q76 i⟩) q86 q88 :); (Transfer.doneBase q72.stage _ q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q72.stage Type ℕ) q91 :) :); (Transfer.discharge _ _ q75 _ _ q71 q93 :) :); (Transfer.discharge _ _ q66 _ _ q62 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52.stage (Type 1) Type) q95 :) :);
        (Transfer.discharge _ _ (Toss n) _ _ q51 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q100 :) :);
        (Transfer.doneClose _ _ q102 :) :); have q105 := (Plot.app (@legal_ieval_const q20.obj q1.obj q21 q20) (plot_id q20) :); have q106 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2 → Bool) (@legal_auto _ _ _ q104 q89 q20) (Plot.app
        (Plot.asLegal q4 q20) q105) :); have q107 := (Transfer.Prog.plot_push _ (fun ρ => Type) q106 (@legal_auto _ _ _ (NSA.instAllLegalEl q6) J q20) :); have q108 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q107
        (@legal_auto _ _ _ (NSA.instAllLegalEl q66) g q20) :); have q109 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q108 (@legal_auto _ _ _ (NSA.instAllLegalEl q75) x q20) :); have q110 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) t q20 :); have q111 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q109 q110) :); have q112 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) _ _
        (fun i => walk g t x (q2 (ieval q21 i))) q40 q111 :); have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk g t x (q2 (ieval q21 i)) * if q22 i = std false then 1 else q25)
        (@legal_auto _ _ _ q28 q29 q20) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q112) :); have q114 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q113 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q20) :); (@Plot.app _ _ _ _ _ _ _ _
        (lf q20) (fun i_1 => HEquiv.eval (walk g t x (q2 (ieval q21 i_1)) * if q22 i_1 = std false then 1 else q25) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q114) :) :); have q118 := (@plot_fun q1 (fun i => NSA.Obj.El Bit) (fun i x =>
        Scale.R G) q5 q117 (fun i => instLawElInternalSpaceDyn Bit) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => f (HEquiv.eval (walk g t x (q2 i_1) * if b = std false then 1 else q25) i)) q116 :);
        (Plot.app q19 q118 :)
      have q120 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q117 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun b => f (HEquiv.eval
        (walk g t x i_1 * if b = std false then 1 else q25) i)) q119
      have q121 := @instHFiniteArr _ _ (instHFiniteHFin n) q13
      have q122 := @instNonemptyElArr (HFin n) _ q17
      let q123 := HDist.measure (HDist.unif q3)
      have q124 := @HMeasure.slim_of_testable _ q123 qi2
      have q125 := @instModMassMeasure q3 G (HDist.unif q3)
      have q126 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q123) (fun i_1 => ravg fun b => f (HEquiv.eval (walk g t x i_1 * if b = std false then 1 else q25) i)) q120
      have q204 := fun (q127 : Probe) (q128 : NSA.Obj.El q127.obj → NSA.Obj.El q3) (q129 : Plot q128) => have q132 := (fun (q130 : NSA.Obj.El q127.obj) => @HEquiv.eval._proof_1 I I (walk g t x (q128 q130)) i :); have q192 := (fun
        (q133 : NSA.Obj.El q127.obj) => have q191 := (fun (q134 : ShelfModel.Stage) => have q189 := (fun (q135 : ShelfModel.Sample → Type) (q136 : Rep q134 I q135) => have q187 := (fun (q137 : ShelfModel.Sample → ℕ)
        (q138 : Rep q134 n q137) => have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q137 (@Transfer.Prog.models_empty q134) q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q139 :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q137 i)) (@Transfer.Prog.models_empty q134) q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q141
        (@Transfer.tr_std q134 Type Bool) :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q142 :); have q186 := (fun (q144 : Reidx q134) (q145 : (i : ShelfModel.Sample) → Fin (q137 (q144.run i)) → Bool)
        (q146 : Rep q144.stage (q128 q133) q145) => have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q135 (q144.run i)) (@Transfer.Prog.models_empty q144.stage) (Rep.reidx q136 q144) :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q135 (q144.run i)) q150 (Rep.reidx q136 q144) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q151 :); have q184 := (fun
        (q147 : ShelfModel.Sample → Type) (q148 : Rep q144.stage J q147) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q147 (@Transfer.Prog.models_empty q144.stage) q148 :); have q153 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q135 (q144.run i) ≃ q135 (q144.run i)) q149 q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q153 :); have q183 := (fun (q155 : Reidx q144.stage)
        (q156 : (i : ShelfModel.Sample) → q147 (q155.run i) → q135 (q144.run (q155.run i)) ≃ q135 (q144.run (q155.run i))) (q157 : Rep q155.stage g q156) => have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q137 (q144.run (q155.run i))) (@Transfer.Prog.models_empty q155.stage) (Rep.reidx (Rep.reidx q138 q144) q155) :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q158 :); have q160 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q137 (q144.run (q155.run i)))) (@Transfer.Prog.models_empty q155.stage) q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q147 (q155.run i)) q160
        (Rep.reidx q148 q155) :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q161 :); have q182 := (fun (q163 : Reidx q155.stage) (q164 : (i : ShelfModel.Sample) → Fin (q137 (q144.run (q155.run
        (q163.run i)))) → q147 (q155.run (q163.run i))) (q165 : Rep q163.stage x q164) => have q168 := (Rep.reidx (Rep.reidx (Rep.reidx q136 q144) q155) q163 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i =>
        q135 (q144.run (q155.run (q163.run i)))) (@Transfer.Prog.models_empty q163.stage) q168 :); have q170 := (Rep.reidx (Rep.reidx (Rep.reidx q138 q144) q155) q163 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q137 (q144.run (q155.run (q163.run i)))) q169 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ (q128 q133) _ (fun i => q145 (q155.run (q163.run i))) q171 (Rep.reidx
        (Rep.reidx q146 q155) q163) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q147 (q155.run (q163.run i))) q172 (Rep.reidx (Rep.reidx q148 q155) q163) :); have q174 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q66 _ g _ (fun i => q156 (q163.run i)) q173 (@Rep.reidx _ q66 _ g q156 q157 q163) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q75 _ x _ q164 q174 q165 :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q135 (q144.run (q155.run (q163.run i)))) q169 q168 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q177 :); have q180 := (fun
        (q166 : ShelfModel.Sample → ℕ) (q167 : Rep q163.stage t q166) => have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q166 q175 q167 :); have q179 := (@Transfer.Prog.fits q163.stage
        ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p =>
        if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q75 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q66 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q6
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) q89 (q128 q133)) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q135 (q144.run (q155.run (q163.run i)))⟩, q137 (q144.run (q155.run
        (q163.run i)))⟩, q145 (q155.run (q163.run i))⟩, q147 (q155.run (q163.run i))⟩, q156 (q163.run i)⟩, q164 i⟩, q166 i⟩) q176 q178 :); (Transfer.doneBase q163.stage _ q179 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q163.stage Type ℕ) q180 :) :); (Transfer.discharge _ _ q75 _ _ q162 q182 :) :); (Transfer.discharge _ _ q66 _ _ q154 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q144.stage
        (Type 1) Type) q184 :) :); (Transfer.discharge _ _ (Toss n) _ _ q143 q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134 Type ℕ) q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q134
        (Type 1) Type) q189 :) :); (Transfer.doneClose _ _ q191 :) :); have q193 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2 → Bool) (@legal_auto _ _ _ q104 q89 q127) q129 :); have q194 := (Transfer.Prog.plot_push _ (fun ρ => Type) q193
        (@legal_auto _ _ _ (NSA.instAllLegalEl q6) J q127) :); have q195 := (@legal_auto _ _ _ (NSA.instAllLegalEl q66) g q127 :); have q196 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q194 q195 :);
        have q197 := (@legal_auto _ _ _ (NSA.instAllLegalEl q75) x q127 :); have q198 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q196 q197 :); have q199 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q127 :);
        have q200 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q192 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q198 q199) :); have q201 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk g t x (q128 i))
        (@legal_auto _ _ _ q28 q29 q127) q200 :); have q202 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q201 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q127) :);
        (@Plot.app _ _ _ _ _ _ _ _ (lf q127) (fun i_1 => HEquiv.eval (walk g t x (q128 i_1)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q132 q202) :)
      have q205 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q117 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => f (HEquiv.eval (walk g t x i_1) i)) q204
      have q206 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q123) (fun i_1 => f (HEquiv.eval (walk g t x i_1) i)) q205
      have q285 := fun (q207 : Probe) (q208 : NSA.Obj.El q207.obj → NSA.Obj.El q3) (q209 : Plot q208) => have q212 := (fun (q210 : NSA.Obj.El q207.obj) => @HEquiv.eval._proof_1 I I (walk g t x (q208 q210)) (HEquiv.eval q25 i) :);
        have q272 := (fun (q213 : NSA.Obj.El q207.obj) => have q271 := (fun (q214 : ShelfModel.Stage) => have q269 := (fun (q215 : ShelfModel.Sample → Type) (q216 : Rep q214 I q215) => have q267 := (fun (q217 : ShelfModel.Sample → ℕ)
        (q218 : Rep q214 n q217) => have q219 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q217 (@Transfer.Prog.models_empty q214) q218 :); have q220 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q219 :);
        have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q217 i)) (@Transfer.Prog.models_empty q214) q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q221
        (@Transfer.tr_std q214 Type Bool) :); have q223 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q222 :); have q266 := (fun (q224 : Reidx q214) (q225 : (i : ShelfModel.Sample) → Fin (q217 (q224.run i)) → Bool)
        (q226 : Rep q224.stage (q208 q213) q225) => have q230 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q215 (q224.run i)) (@Transfer.Prog.models_empty q224.stage) (Rep.reidx q216 q224) :);
        have q231 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q215 (q224.run i)) q230 (Rep.reidx q216 q224) :); have q232 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q231 :); have q264 := (fun
        (q227 : ShelfModel.Sample → Type) (q228 : Rep q224.stage J q227) => have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ q227 (@Transfer.Prog.models_empty q224.stage) q228 :); have q233 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q215 (q224.run i) ≃ q215 (q224.run i)) q229 q232 :); have q234 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q233 :); have q263 := (fun (q235 : Reidx q224.stage)
        (q236 : (i : ShelfModel.Sample) → q227 (q235.run i) → q215 (q224.run (q235.run i)) ≃ q215 (q224.run (q235.run i))) (q237 : Rep q235.stage g q236) => have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q217 (q224.run (q235.run i))) (@Transfer.Prog.models_empty q235.stage) (Rep.reidx (Rep.reidx q218 q224) q235) :); have q239 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q238 :); have q240 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q217 (q224.run (q235.run i)))) (@Transfer.Prog.models_empty q235.stage) q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q227 (q235.run i)) q240
        (Rep.reidx q228 q235) :); have q242 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q241 :); have q262 := (fun (q243 : Reidx q235.stage) (q244 : (i : ShelfModel.Sample) → Fin (q217 (q224.run (q235.run
        (q243.run i)))) → q227 (q235.run (q243.run i))) (q245 : Rep q243.stage x q244) => have q248 := (Rep.reidx (Rep.reidx (Rep.reidx q216 q224) q235) q243 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i =>
        q215 (q224.run (q235.run (q243.run i)))) (@Transfer.Prog.models_empty q243.stage) q248 :); have q250 := (Rep.reidx (Rep.reidx (Rep.reidx q218 q224) q235) q243 :); have q251 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q217 (q224.run (q235.run (q243.run i)))) q249 q250 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Toss n) _ (q208 q213) _ (fun i => q225 (q235.run (q243.run i))) q251 (Rep.reidx
        (Rep.reidx q226 q235) q243) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q227 (q235.run (q243.run i))) q252 (Rep.reidx (Rep.reidx q228 q235) q243) :); have q254 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q66 _ g _ (fun i => q236 (q243.run i)) q253 (@Rep.reidx _ q66 _ g q236 q237 q243) :); have q255 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q75 _ x _ q244 q254 q245 :);
        have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q215 (q224.run (q235.run (q243.run i)))) q249 q248 :); have q258 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q257 :); have q260 := (fun
        (q246 : ShelfModel.Sample → ℕ) (q247 : Rep q243.stage t q246) => have q256 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q246 q255 q247 :); have q259 := (@Transfer.Prog.fits q243.stage
        ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec 1 (fun i p =>
        if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 ⟨i, h⟩ = false then 1 else ρ.1.1.2 (ρ.1.2 ⟨i, h⟩) else p) ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q75 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q66 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type) q6
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Toss n) q89 (q208 q213)) J) g) x) t) (HPerm I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q215 (q224.run (q235.run (q243.run i)))⟩, q217 (q224.run (q235.run
        (q243.run i)))⟩, q225 (q235.run (q243.run i))⟩, q227 (q235.run (q243.run i))⟩, q236 (q243.run i)⟩, q244 i⟩, q246 i⟩) q256 q258 :); (Transfer.doneBase q243.stage _ q259 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q243.stage Type ℕ) q260 :) :); (Transfer.discharge _ _ q75 _ _ q242 q262 :) :); (Transfer.discharge _ _ q66 _ _ q234 q263 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q224.stage
        (Type 1) Type) q264 :) :); (Transfer.discharge _ _ (Toss n) _ _ q223 q266 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q214 Type ℕ) q267 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q214
        (Type 1) Type) q269 :) :); (Transfer.doneClose _ _ q271 :) :); have q273 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2 → Bool) (@legal_auto _ _ _ q104 q89 q207) q209 :); have q274 := (Transfer.Prog.plot_push _ (fun ρ => Type) q273
        (@legal_auto _ _ _ (NSA.instAllLegalEl q6) J q207) :); have q275 := (@legal_auto _ _ _ (NSA.instAllLegalEl q66) g q207 :); have q276 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) q274 q275 :);
        have q277 := (@legal_auto _ _ _ (NSA.instAllLegalEl q75) x q207 :); have q278 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) q276 q277 :); have q279 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q207 :);
        have q280 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q272 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q278 q279) :); have q281 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk g t x (q208 i))
        (@legal_auto _ _ _ q28 q29 q207) q280 :); have q282 := (@legal_auto _ _ _ (NSA.instAllLegalEl I) (HEquiv.eval q25 i) q207 :); have q283 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q281 q282 :);
        (@Plot.app _ _ _ _ _ _ _ _ (lf q207) (fun i_1 => HEquiv.eval (walk g t x (q208 i_1)) (HEquiv.eval q25 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q212 q283) :)
      have q286 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q117 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => f (HEquiv.eval (walk g t x i_1) (HEquiv.eval q25 i))) q285
      have q287 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q123) (fun i_1 => f (HEquiv.eval (walk g t x i_1) (HEquiv.eval q25 i))) q286
      have q288 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q289 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q124 q125 _ (@instSupportSupp q3 q123)
      have q290 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q126 (Sums.div _ 2 (Sums.add _ q206 q287)) True.intro q0)); intro y
  have a : (std true : Bit) ≠ std false := by (suffices q0 : ¬true = false from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                  have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                                                  exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
  rw [ravg_bit (h := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) I) J_1) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) ‹Plot x_1›) (legal_auto (std false) J_1)) (legal_auto 1 J_1) (legal_auto (ieval g
    (peek t x)) J_1))) (legal_auto (walk g t x y) J_1)))) (legal_auto i J_1)))) _]
  simp [a]

/-- Walk net. -/
def power [Testable (Route n J)] : Net I (Route n J) :=
  (show Legal (fun z : Route n J => walk g n (ifst z) (isnd z)) from by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (Route n J)) (β := fun i x => NSA.Obj.El (HPerm I)) fun J_1 r x a => Transfer.Prog.plot_read
                                                                          ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ) (fun ρ =>
                                                                          Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec (motive := fun x => Equiv.Perm ρ.1.1.1.1.1.1.2) 1 (fun i p => if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2
                                                                          (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2) = false then 1 else ρ.1.1.2 (ρ.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2)) else p) ρ.2) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
    ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) n) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
    (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J))
    (Toss n)) J_1) ‹Plot (α := fun i => NSA.Obj.El (Route n J)) (S := internalSpace Dyn) x›))) (legal_auto J J_1)) (legal_auto g J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) (Toss n)) J_1) ‹Plot (α := fun i => NSA.Obj.El (Route n J)) (S := internalSpace Dyn) x›))) (legal_auto n J_1))).internal.choose

omit [Nonempty J] in
theorem power_eq [Testable (Route n J)] (z : Route n J) :
    power g z = walk g n (ifst z) (isnd z) :=
  congrFun (show Legal (fun z : Route n J => walk g n (ifst z) (isnd z)) from by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El (Route n J)) (β := fun i x => NSA.Obj.El (HPerm I)) fun J_1 r x a => Transfer.Prog.plot_read
                                                                                   ((_ : (ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) × ℕ)
                                                                                   (fun ρ => Equiv.Perm ρ.1.1.1.1.1.1.2) (fun ρ => Nat.rec (motive := fun x => Equiv.Perm ρ.1.1.1.1.1.1.2) 1 (fun i p =>
                                                                                   if h : i < ρ.1.1.1.1.1.2 then p * if ρ.1.1.1.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2) = false then 1 else ρ.1.1.2 (ρ.1.2 (⟨i, h⟩ : Fin ρ.1.1.1.1.1.2)) else p) ρ.2)
                                                                                   (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) × (Fin ρ.1.1.1.2 → ρ.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
    ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) × (ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.2) (Transfer.Prog.plot_push
    ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) × Type) (fun ρ => ρ.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (Fin ρ.2 → Bool)) (fun ρ => Type)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Fin ρ.2 → Bool) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) n) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
    (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J))
    (Toss n)) J_1) ‹Plot (α := fun i => NSA.Obj.El (Route n J)) (S := internalSpace Dyn) x›))) (legal_auto J J_1)) (legal_auto g J_1)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Draw n J)) (Toss n)) J_1) ‹Plot (α := fun i => NSA.Obj.El (Route n J)) (S := internalSpace Dyn) x›))) (legal_auto n J_1))
    ).internal.choose_spec.symm z
