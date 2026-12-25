-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Action
public import OAI.NumberTheory.EllipticRank.XTR.Current.Kit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

namespace Core
variable {U R : Type}

/-- XOR translation. -/
def flip (a : R → U → Bool) : Equiv.Perm (R → U → Bool) :=
  Function.Involutive.toPerm (fun x r i => xor (x r i) (a r i)) (by intro x; funext; simp)

@[simp] theorem flip_app (a x : R → U → Bool) (r i) :
    flip a x r i = xor (x r i) (a r i) := rfl

end Core

open scoped Classical
variable {U R : NSA.Obj.{0}}

def flip (a : Tape U R) : HPerm (Tape U R) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → (delta% (delta% ρ.1).2) → Bool)) (fun ρ => Equiv.Perm
  ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool)) (fun ρ => Core.flip (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → (delta% (delta% ρ.1).2) → Bool) (Tape U R)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) a) (HPerm (Tape U R)) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ R _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 U q4) => have q7 := (Transfer.Prog.models_push _
                                                     (fun ρ => Type) (GermKit.U.standard Type) _ U _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _
                                                     (fun i => Bool) q7 (@Transfer.tr_std q1 Type Bool) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ (Packet U) _ (fun i => q4 i → Bool) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q25 := (fun (q12 : Reidx q1)
                                                     (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → q4 (q12.run i) → Bool) (q14 : Rep q12.stage a q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ U _ (fun i => q4 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ R _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.2 → Bool)
                                                     (Tape U R) _ a _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage)
                                                     (Rep.reidx q3 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q4 (q12.run i) → Bool) q18
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q15 (@Transfer.tr_std _ Type Bool))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q2 (q12.run i) → q4 (q12.run i) → Bool)
                                                     (@Transfer.Prog.models_empty q12.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q2 (q12.run i) → q4
                                                     (q12.run i) → Bool) q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q12.stage
                                                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Core.flip ρ.2) (Transfer.Prog.push
                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 → Bool) (Tape U R) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) a) (HPerm (Tape U R)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q12.run i)⟩, q2
                                                     (q12.run i)⟩, q13 i⟩) q17 q23 :); (Transfer.doneBase q12.stage _ q24 :) :); (Transfer.discharge _ _ (Tape U R) _ _ q11 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                     (Type 1) Type) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
                                                   exact Transfer.doneClose _ _ q30))

@[simp] theorem flip_flip (a x : Tape U R) : flip a (flip a x) = x := by
  (suffices q0 : ∀ {x5 : Type}, ∀ {x6 : Type}, ∀ (x7 : x5 → x6 → Bool), ∀ (x8 : x5 → x6 → Bool), @Eq (x5 → x6 → Bool) (@DFunLike.coe ((x5 → x6 → Bool) ≃ (x5 → x6 → Bool)) (x5 → x6 → Bool) (fun x => x5 → x6 → Bool) _ (Core.flip x7)
     (@DFunLike.coe ((x5 → x6 → Bool) ≃ (x5 → x6 → Bool)) (x5 → x6 → Bool) (fun x => x5 → x6 → Bool) _ (Core.flip x7) x8)) x8 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q16 := Tape U R
      let q26 := flip a
      have q27 := @HEquiv.eval._proof_1 q16 q16 q26 (HEquiv.eval q26 x)
      have q65 := fun (q36 : ShelfModel.Stage) => have q63 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 R q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q37 (@Transfer.Prog.models_empty q36) q38 :);
        have q61 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q36 U q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q39 (@Transfer.Prog.models_empty q36) q40 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q42 (@Transfer.tr_std q36 Type Bool) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (Packet U) _ (fun i => q39 i → Bool) q41 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q60 := (fun (q47 : Reidx q36) (q48 : (i : ShelfModel.Sample) → q37 (q47.run i) → q39
        (q47.run i) → Bool) (q49 : Rep q47.stage a q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q39 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q40 q47) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q37 (q47.run i)) q50 (Rep.reidx q38 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ρ.1.2 → Bool) q16 _ a _ q48 q51 q49 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q37 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q38 q47) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _
        (fun i => q39 (q47.run i) → Bool) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q50 (@Transfer.tr_std _ Type Bool))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q37 (q47.run i) → q39 (q47.run i) → Bool) (@Transfer.Prog.models_empty q47.stage) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q37 (q47.run i) → q39 (q47.run i) → Bool) q56 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q57 :);
        have q59 := (@Transfer.Prog.fits q47.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Core.flip ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 → Bool) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) a) (HPerm q16)
        (fun i => ⟨⟨⟨PUnit.unit, q39 (q47.run i)⟩, q37 (q47.run i)⟩, q48 i⟩) q52 q58 :); (Transfer.doneBase q47.stage _ q59 :) :); (Transfer.discharge _ _ q16 _ _ q46 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36
        (Type 1) Type) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q63 :)
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q77 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q8 (@Transfer.tr_std q1 Type Bool) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i =>
        q5 i → Bool) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q76 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) → Bool)
        (q15 : Rep q13.stage a q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q18
        (@Transfer.tr_std q13.stage Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5
        (q13.run i) → Bool) q17 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q75 := (fun (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → q2 (q13.run (q23.run i)) → q5 (q13.run
        (q23.run i)) → Bool) (q25 : Rep q23.stage x q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q13.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q13) q23) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q13) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ Bit _ (fun i => Bool) q29 (@Transfer.tr_std q23.stage Type Bool) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _
        (fun i => q5 (q13.run (q23.run i)) → Bool) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q2 (q13.run
        (q23.run i)) → q5 (q13.run (q23.run i)) → Bool) (@Transfer.Prog.models_empty q23.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q2 (q13.run (q23.run i)) → q5 (q13.run
        (q23.run i)) → Bool) q34 q33 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ (@Transfer.Prog.models_push _ _ _ q16 _ a _ _ (@Transfer.Prog.models_push _ _ _ q4 _ R _ _ q29 (Rep.reidx
        (Rep.reidx q3 q13) q23)) (@Rep.reidx _ q16 _ a q14 q15 q23)) :); have q67 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q16 q16) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q16) q16) q26 (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q23.run i)) → q5 (q13.run (q23.run i)) → Bool⟩, q2 (q13.run
        (q23.run i)) → q5 (q13.run (q23.run i)) → Bool⟩) (fun i => Core.flip (q14 (q23.run i))) q35 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q16 q16 q26 x) _
        (@Transfer.Prog.models_push _ _ _ q16 _ x _ q24 q67 q25) :); have q69 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q16 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q16 q16) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q16) q16) q26)
        (HEquiv.eval q26 x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q23.run i)) → q5 (q13.run (q23.run i)) → Bool⟩, q2 (q13.run (q23.run i)) → q5 (q13.run (q23.run i)) → Bool⟩, Core.flip (q14 (q23.run i))⟩) (fun i => DFunLike.coe (Core.flip
        (q14 (q23.run i))) (q24 i)) q67 q68 :); have q70 := (Transfer.tr_eq _ _ (HEquiv.eval q26 (HEquiv.eval q26 x)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q69) q25 :); have q73 := (fun (q71 : ShelfModel.Sample) => @q0 (q2 (q13.run
        (q23.run q71))) (q5 (q13.run (q23.run q71))) (q14 (q23.run q71)) (q24 q71) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q70 q73) :) :); (Transfer.discharge _ _ q16 _ _ q22 q75 :) :);
        (Transfer.discharge _ _ q16 _ _ q12 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear U R flip_flip a x; intro R U a x); funext; simp

def single (i : U) (b : Packet R) : HPerm (Tape U R) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) × ((delta% (delta% ρ.1).2) → Bool)) (fun ρ => Equiv.Perm
    ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Bool)) (fun ρ => Core.flip fun r j => if j = (delta% (delta% ρ.1).2) then (delta% ρ.2) r else false) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) → Bool) (Packet R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2)) U
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) i) b) (HPerm (Tape U R)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
         have q27 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage R q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q9 (@Transfer.tr_std q4.stage Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
         have q26 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → q7 (q12.run i) → Bool) (q14 : Rep q12.stage b q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2
         (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ (fun i => q7 (q12.run i)) q15
         (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
         (Packet R) _ b _ q13 q17 q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ (fun i => q7 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q4.run (q12.run i)) → Bool) q19 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q15
         (@Transfer.tr_std _ Type Bool))) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q7
         (q12.run i) → q2 (q4.run (q12.run i)) → Bool) (@Transfer.Prog.models_empty q12.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q7 (q12.run i) → q2 (q4.run
         (q12.run i)) → Bool) q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q12.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool))
         (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r j => if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty U) R) i) b) (HPerm (Tape U R)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run i))⟩, q7 (q12.run i)⟩, q5 (q12.run i)⟩, q13 i⟩) q18 q24 :); (Transfer.doneBase q12.stage _ q25 :) :);
         (Transfer.discharge _ _ (Packet R) _ _ q11 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q27 :) :); (Transfer.discharge _ _ _ _ _ q3 q29 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
       exact Transfer.doneClose _ _ q32))

@[simp] theorem single_single (i : U) (b : Packet R) (x : Tape U R) :
    single i b (single i b x) = x := by (suffices q0 : ∀ {R U : Type} (i : U) (b : R → Bool) (x : R → U → Bool), DFunLike.coe (F := (R → U → Bool) ≃ (R → U → Bool)) (α := R → U → Bool) (β := fun (x : R → U → Bool) => R → U → Bool)
                                           (Core.flip fun (r : R) (j : U) => if j = i then b r else false) (DFunLike.coe (F := (R → U → Bool) ≃ (R → U → Bool)) (β := fun (x : R → U → Bool) => R → U → Bool) (Core.flip fun (r : R) (j : U) =>
                                           if j = i then b r else false) x : R → U → Bool) = x from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q4 := GermKit.U.standard Type
                                            let q25 := Tape U R
                                            let q26 := single i b
                                            let q27 := HEquiv.eval q26 x
                                            have q67 := fun (q36 : ShelfModel.Stage) => have q65 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 U q37) => have q64 := (fun (q39 : Reidx q36) (q40 : (i : ShelfModel.Sample) → q37
                                              (q39.run i)) (q41 : Rep q39.stage i q40) => have q62 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q39.stage R q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q42
                                              (@Transfer.Prog.models_empty q39.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q44 (@Transfer.tr_std q39.stage Type Bool) :);
                                              have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q61 := (fun (q47 : Reidx q39.stage) (q48 : (i : ShelfModel.Sample) → q42 (q47.run i) → Bool)
                                              (q49 : Rep q47.stage b q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q37 (q39.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx
                                              (Rep.reidx q38 q39) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q42 (q47.run i)) q50 (Rep.reidx q43 q47) :); have q52 := (Transfer.Prog.models_push _
                                              (fun ρ => ρ.1.2) U _ i _ (fun i => q40 (q47.run i)) q51 (Rep.reidx q41 q47) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Packet R) _ b _ q48 q52 q49 :);
                                              have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q42 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q43 q47) :);
                                              have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q37 (q39.run (q47.run i)) → Bool) q54 (@Transfer.Prog.rep_readType _ _ _ _ _
                                              (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q50 (@Transfer.tr_std _ Type Bool))) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :);
                                              have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q42 (q47.run i) → q37 (q39.run (q47.run i)) → Bool) (@Transfer.Prog.models_empty q47.stage) q56 :);
                                              have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q42 (q47.run i) → q37 (q39.run (q47.run i)) → Bool) q57 q56 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              ρ.1.2 ≃ ρ.2) _ _ q58 :); have q60 := (@Transfer.Prog.fits q47.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool))
                                              (fun ρ => Core.flip fun r j => if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push
                                              ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                              Type) q4 Transfer.Prog.empty U) R) i) b) (HPerm q25) (fun i => ⟨⟨⟨⟨PUnit.unit, q37 (q39.run (q47.run i))⟩, q42 (q47.run i)⟩, q40 (q47.run i)⟩, q48 i⟩) q53 q59 :);
                                              (Transfer.doneBase q47.stage _ q60 :) :); (Transfer.discharge _ _ (Packet R) _ _ q46 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage (Type 1) Type) q62 :) :);
                                              (Transfer.discharge _ _ _ _ _ q38 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q65 :)
                                            have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q84 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) =>
                                              have q83 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q5 (q7.run i)) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2
                                              (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q10
                                              (@Transfer.tr_std q7.stage Type Bool) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q82 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2
                                              (q7.run (q13.run i)) → Bool) (q15 : Rep q13.stage b q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q7.run (q13.run i)))
                                              (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q7.run (q13.run i)))
                                              (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q17
                                              (@Transfer.tr_std q13.stage Type Bool) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _
                                              (fun i => q5 (q7.run (q13.run i)) → Bool) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q81 := (fun (q22 : Reidx q13.stage)
                                              (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q22.run i))) → q5 (q7.run (q13.run (q22.run i))) → Bool) (q24 : Rep q22.stage x q23) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Type) q4 _ R _ (fun i => q2 (q7.run (q13.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q22) :); have q29 := (Transfer.Prog.models_push _
                                              (fun ρ => Type) q4 _ U _ (fun i => q5 (q7.run (q13.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q13) q22) :);
                                              have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q29 (@Transfer.tr_std q22.stage Type Bool) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 (q7.run (q13.run (q22.run i))) → Bool) q28 q31 :);
                                              have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q7.run (q13.run (q22.run i))) → q5
                                              (q7.run (q13.run (q22.run i))) → Bool) (@Transfer.Prog.models_empty q22.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q7.run (q13.run
                                              (q22.run i))) → q5 (q7.run (q13.run (q22.run i))) → Bool) q34 q33 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q7.run (q13.run (q22.run i)))) q29
                                              (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q22) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ (fun i => q8 (q13.run (q22.run i))) q68 (Rep.reidx
                                              (Rep.reidx q9 q13) q22) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Packet R) _ b _ (fun i => q14 (q22.run i)) q69 (Rep.reidx q15 q22) :);
                                              have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q70 :); have q72 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                              ρ.1.2 ≃ ρ.2) (HEquiv q25 q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q25) q26 (fun i =>
                                              ⟨⟨PUnit.unit, q2 (q7.run (q13.run (q22.run i))) → q5 (q7.run (q13.run (q22.run i))) → Bool⟩, q2 (q7.run (q13.run (q22.run i))) → q5 (q7.run (q13.run (q22.run i))) → Bool⟩) (fun i => Core.flip
                                              fun r j => if j = q8 (q13.run (q22.run i)) then q14 (q22.run i) r else false) q35 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q25 q25 q26 x) _
                                              (@Transfer.Prog.models_push _ _ _ q25 _ x _ q23 q72 q24) :); have q74 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q25
                                              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q25 q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q25) q26) q27 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run (q22.run i))) → q5 (q7.run (q13.run (q22.run i))) → Bool⟩, q2
                                              (q7.run (q13.run (q22.run i))) → q5 (q7.run (q13.run (q22.run i))) → Bool⟩, Core.flip fun r j => if j = q8 (q13.run (q22.run i)) then q14 (q22.run i) r else false⟩) (fun i => DFunLike.coe
                                              (Core.flip fun r j => if j = q8 (q13.run (q22.run i)) then q14 (q22.run i) r else false) (q23 i)) q72 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (@HEquiv.eval._proof_1 q25 q25 q26 q27) _ q74 :); have q76 := (Transfer.tr_eq _ _ (HEquiv.eval q26 q27) _ _ _ q75 q24 :); have q79 := (fun (q77 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run
                                              (q22.run q77)))) (q5 (q7.run (q13.run (q22.run q77)))) (q8 (q13.run (q22.run q77))) (q14 (q22.run q77)) (q23 q77) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q76 q79) :) :);
                                              (Transfer.discharge _ _ q25 _ _ q21 q81 :) :); (Transfer.discharge _ _ (Packet R) _ _ q12 q82 :) :); (Transfer.discharge _ _ _ _ _ q6 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 (Type 1) Type) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                            exact Transfer.doneClose _ _ q88); clear U R single_single i b x; intro R U i b x); funext; simp

def column (i : U) (x : Tape U R) : Packet R := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool)) × (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Bool) (fun ρ r => (delta% (delta% ρ.1).2) r (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool)) (fun ρ =>
  (delta% (delta% ρ.1).2)) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2) → Bool) (Tape U R) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R) U) x) i) (Packet R) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ R _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 U q4) => have q7 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) (GermKit.U.standard Type) _ U _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _
                                                       (fun i => Bool) q7 (@Transfer.tr_std q1 Type Bool) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q4 i → Bool) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q27 := (fun
                                                       (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → q4 (q12.run i) → Bool) (q14 : Rep q12.stage x q13) => have q25 := (fun (q15 : Reidx q12.stage)
                                                       (q16 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _
                                                       (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ U _ (fun i => q4 (q12.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → Bool)
                                                       (Tape U R) _ x _ (fun i => q13 (q15.run i)) q19 (@Rep.reidx _ _ _ x q13 q14 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ q16 q20 q17 :);
                                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q18 (@Transfer.tr_std q15.stage Type Bool) :);
                                                       have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q15.stage
                                                       ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ r => ρ.1.2 r ρ.2) (Transfer.Prog.push
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) (Tape U R)
                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty R) U) x) i) (Packet R) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q15.run i))⟩, q4 (q12.run (q15.run i))⟩, q13
                                                       (q15.run i)⟩, q16 i⟩) q21 q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q12) q25 :) :); (Transfer.discharge _ _
                                                       (Tape U R) _ _ q11 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
                                                     exact Transfer.doneClose _ _ q32))

/-- Column permutation. -/
def ren (p : HPerm U) : HPerm (Tape U R) := align (sew p)
theorem legal_ren : Legal (@ren) := by unfold ren; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_read
                                         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2)
                                         (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => (ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr ρ.2
  (Equiv.refl Bool)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))

theorem ren_column (p : HPerm U) (x : Tape U R) r i :
    ren p x r (p i) = x r i := by unfold ren; (suffices q0 : ∀ {U R : Type} (p : U ≃ U) (x : R → U → Bool) (r : R) (i : U), DFunLike.coe (Equiv.arrowCongr (Equiv.refl R) (Equiv.arrowCongr p (Equiv.refl Bool))) x r
                                                 (DFunLike.coe p i) = x r i from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q27 := HEquiv.eval (align (sew p)) x
                                                  let q28 := ieval q27 r
                                                  have q36 := @HEquiv.eval._proof_1 (Tape U R) (Tape U R) (align (sew p)) x
                                                  have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                    (GermKit.U.standard Type) _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2 q6 q3 :);
                                                    have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q76 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 R q4) => have q75 := (fun (q9 : Reidx q1)
                                                    (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q2 (q9.run i)) (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _
                                                    (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2
                                                    (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q13
                                                    (@Transfer.tr_std q9.stage Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                    (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q9.run i) → Bool) q12 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q74 := (fun
                                                    (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → q4 (q9.run (q18.run i)) → q2 (q9.run (q18.run i)) → Bool) (q20 : Rep q18.stage x q19) => have q72 := (fun (q21 : Reidx q18.stage)
                                                    (q22 : (i : ShelfModel.Sample) → q4 (q9.run (q18.run (q21.run i)))) (q23 : Rep q21.stage r q22) => have q70 := (fun (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → q2 (q9.run
                                                    (q18.run (q21.run (q24.run i))))) (q26 : Rep q24.stage i q25) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q18) q21) q24 :); have q30 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run (q18.run (q21.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q29 :);
                                                    have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q30 (@Transfer.tr_std q24.stage Type Bool) :);
                                                    have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q18) q21) q24 :);
                                                    have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ (fun i => q4 (q9.run (q18.run (q21.run (q24.run i)))))
                                                    (@Transfer.Prog.models_empty q24.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q9.run (q18.run (q21.run
                                                    (q24.run i)))) → Bool) q34 q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) _ p _ (fun i => q10 (q18.run (q21.run (q24.run i)))) q30 (@Rep.reidx _ _ _ p _
                                                    (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q10 q11 q18) q21) q24) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 U p) _ q37 :); have q39 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run (q18.run (q21.run (q24.run i))))) q34 q29 :); have q40 := (@Transfer.Prog.models_push q24.stage
                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R) U) (sew p) (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q18.run (q21.run (q24.run i))))⟩, q2 (q9.run
                                                    (q18.run (q21.run (q24.run i))))⟩) (fun i => Equiv.arrowCongr (q10 (q18.run (q21.run (q24.run i)))) (Equiv.refl Bool)) q39 q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@align._proof_1 U R (sew p)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q4 (q9.run (q18.run (q21.run
                                                    (q24.run i)))) → q2 (q9.run (q18.run (q21.run (q24.run i)))) → Bool) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q35) :);
                                                    have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q4
                                                    (q9.run (q18.run (q21.run (q24.run i)))) → q2 (q9.run (q18.run (q21.run (q24.run i)))) → Bool) q42 q43 :); have q45 := (@Transfer.Prog.models_push q24.stage
                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape U R) (Tape U R)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape U R)) (Tape U R)) (align (sew p)) (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q18.run (q21.run
                                                    (q24.run i)))) → q2 (q9.run (q18.run (q21.run (q24.run i)))) → Bool⟩, q4 (q9.run (q18.run (q21.run (q24.run i)))) → q2 (q9.run (q18.run (q21.run (q24.run i)))) → Bool⟩) (fun i =>
                                                    Equiv.arrowCongr (Equiv.refl (q4 (q9.run (q18.run (q21.run (q24.run i)))))) (Equiv.arrowCongr (q10 (q18.run (q21.run (q24.run i)))) (Equiv.refl Bool))) q44 q41 :);
                                                    have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tape U R) _ x _ (fun i => q19 (q21.run (q24.run i))) q45 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q19 q20 q21) q24) :);
                                                    have q47 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr R (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R) (Packet U)) q27 (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q18.run
                                                    (q21.run (q24.run i))))⟩, q2 (q9.run (q18.run (q21.run (q24.run i)))) → Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q4 (q9.run (q18.run (q21.run (q24.run i))))))
                                                    (Equiv.arrowCongr (q10 (q18.run (q21.run (q24.run i)))) (Equiv.refl Bool))) (q19 (q21.run (q24.run i)))) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q46) :);
                                                    have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) R _ r _ (fun i => q22 (q24.run i)) q47 (Rep.reidx q23 q24) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 R
                                                    (Packet U) q27 r) _ q48 :); have q50 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr U Bit) (Transfer.Prog.push
                                                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) Bit) q28 (fun i =>
                                                    ⟨⟨PUnit.unit, q2 (q9.run (q18.run (q21.run (q24.run i))))⟩, Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q4 (q9.run (q18.run (q21.run (q24.run i)))))) (Equiv.arrowCongr
                                                    (q10 (q18.run (q21.run (q24.run i)))) (Equiv.refl Bool))) (q19 (q21.run (q24.run i))) (q22 (q24.run i))) q31 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                    (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run (q18.run (q21.run (q24.run i))))) q30 q29 :); have q52 := (Rep.reidx (@Rep.reidx _ _ _ p _
                                                    (@Rep.reidx _ _ _ p q10 q11 q18) q21) q24 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) _ p _ (fun i => q10 (q18.run (q21.run (q24.run i)))) q51 q52 :);
                                                    have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ i _ q25 q53 q26 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 U U p i) _ q54 :);
                                                    have q56 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                    (fun ρ => ρ.1.2 → ρ.2) (Arr U Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                    (GermKit.U.standard Type) Transfer.Prog.empty U) Bit) q28) (HEquiv.eval p i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q18.run (q21.run (q24.run i))))⟩, Bool⟩, DFunLike.coe (Equiv.arrowCongr
                                                    (Equiv.refl (q4 (q9.run (q18.run (q21.run (q24.run i)))))) (Equiv.arrowCongr (q10 (q18.run (q21.run (q24.run i)))) (Equiv.refl Bool))) (q19 (q21.run (q24.run i))) (q22 (q24.run i))⟩)
                                                    (fun i => DFunLike.coe (q10 (q18.run (q21.run (q24.run i)))) (q25 i)) q50 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 U Bit q28 (HEquiv.eval p i)) _ q56 :);
                                                    have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr R (Packet U)) _ x _ (fun i => q19 (q21.run (q24.run i))) q35 (@Rep.reidx _ _ _ x _
                                                    (@Rep.reidx _ _ _ x q19 q20 q21) q24) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) R _ r _ (fun i => q22 (q24.run i)) q58 (Rep.reidx q23 q24) :);
                                                    have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 R (Packet U) x r) _ q59 :); have q61 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                    ρ.1.2 → ρ.2) (Arr U Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                    (GermKit.U.standard Type) Transfer.Prog.empty U) Bit) (ieval x r) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q18.run (q21.run (q24.run i))))⟩, Bool⟩) (fun i => q19 (q21.run (q24.run i)) (q22
                                                    (q24.run i))) q31 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ i _ q25 q61 q26 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 U Bit
                                                    (ieval x r) i) _ q62 :); have q64 := (Transfer.tr_eq _ _ (ieval q28 (HEquiv.eval p i)) (ieval (ieval x r) i) _ _ q57 q63 :);
                                                    have q68 : (∀ (q65 : ShelfModel.Sample), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q4 (q9.run (q18.run (q21.run (q24.run q65)))))) (Equiv.arrowCongr (q10 (q18.run (q21.run
                                                      (q24.run q65)))) (Equiv.refl Bool))) (q19 (q21.run (q24.run q65))) (q22 (q24.run q65)) (DFunLike.coe (q10 (q18.run (q21.run (q24.run q65)))) (q25 q65)) = q19 (q21.run (q24.run q65)) (q22
                                                      (q24.run q65)) (q25 q65)) := (fun (q65 : ShelfModel.Sample) => let q66 := (q18.run (q21.run (q24.run q65)) :); (@q0 (q2 (q9.run q66)) (q4 (q9.run q66)) (q10 q66) (q19 (q21.run
                                                    (q24.run q65))) (q22 (q24.run q65)) (q25 q65) :) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q64 q68) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q3 q9) q18) q21) q70 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q18) q72 :) :); (Transfer.discharge _ _ (Tape U R) _ _ q17 q74 :) :);
                                                    (Transfer.discharge _ _ (HPerm U) _ _ q8 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
                                                  exact Transfer.doneClose _ _ q80); clear U R ren_column p x r i; intro U R p x r i); simp [Equiv.arrowCongr_apply]

theorem ren_mul (p q : HPerm U) :
    ren (p*q) = ren (R:=R) p * ren q := by
  apply HEquiv.ext; intro x
  unfold ren; (suffices qqq0 : ∀ {R U : Type} (q p : U ≃ U) (x : R → U → Bool), DFunLike.coe (Equiv.arrowCongr (Equiv.refl R) (Equiv.arrowCongr (Equiv.trans q p) (Equiv.refl Bool))) x = DFunLike.coe (Equiv.trans (Equiv.arrowCongr
                 (Equiv.refl R) (Equiv.arrowCongr q (Equiv.refl Bool))) (Equiv.arrowCongr (Equiv.refl R) (Equiv.arrowCongr p (Equiv.refl Bool)))) x from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let qq4 := GermKit.U.standard Type
                  let qq28 := Tape U R
                  let qq29 := sew (p * q)
                  let qq50 := HEquiv qq28 qq28
                  let qq54 : (NSA.Obj.El (HPerm qq28)) := align (sew p) * align (sew q)
                  have qq55 := @hetrans._proof_1 qq28 qq28 qq28 (align (sew q)) (align (sew p))
                  have qq80 := fun (qq1 : ShelfModel.Stage) => have qq78 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 R qq2) => have qq76 := (fun (qq5 : ShelfModel.Sample → Type) (qq6 : Rep qq1 U qq5) =>
                    have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ U _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ U _ qq5 qq7 qq6 :);
                    have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq8 :); have qq75 := (fun (qq10 : Reidx qq1) (qq11 : (i : ShelfModel.Sample) → qq5 (qq10.run i) ≃ qq5 (qq10.run i)) (qq12 : Rep qq10.stage q qq11) =>
                    have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ U _ (fun i => qq5 (qq10.run i)) (@Transfer.Prog.models_empty qq10.stage) (Rep.reidx qq6 qq10) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) qq4 _ U _ (fun i => qq5 (qq10.run i)) qq13 (Rep.reidx qq6 qq10) :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq14 :); have qq74 := (fun (qq16 : Reidx qq10.stage)
                    (qq17 : (i : ShelfModel.Sample) → qq5 (qq10.run (qq16.run i)) ≃ qq5 (qq10.run (qq16.run i))) (qq18 : Rep qq16.stage p qq17) => have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ R _ (fun i => qq2 (qq10.run
                    (qq16.run i))) (@Transfer.Prog.models_empty qq16.stage) (Rep.reidx (Rep.reidx qq3 qq10) qq16) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ U _ (fun i => qq5 (qq10.run (qq16.run i)))
                    (@Transfer.Prog.models_empty qq16.stage) (Rep.reidx (Rep.reidx qq6 qq10) qq16) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq20 (@Transfer.tr_std qq16.stage Type Bool) :);
                    have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet U) _ (fun i => qq5 (qq10.run (qq16.run i)) → Bool) qq19 qq22 :);
                    have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq23 :); have qq73 := (fun (qq25 : Reidx qq16.stage) (qq26 : (i : ShelfModel.Sample) → qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run
                    (qq16.run (qq25.run i))) → Bool) (qq27 : Rep qq25.stage x qq26) => have qq30 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq10) qq16) qq25 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ R _ (fun i => qq2
                    (qq10.run (qq16.run (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) qq30 :); have qq32 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq10) qq16) qq25 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) qq4 _ U _ (fun i => qq5 (qq10.run (qq16.run (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq33
                    (@Transfer.tr_std qq25.stage Type Bool) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet U) _ (fun i => qq5
                    (qq10.run (qq16.run (qq25.run i))) → Bool) qq31 qq35 :); have qq37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq28 _ (fun i => qq2
                    (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool) (@Transfer.Prog.models_empty qq25.stage) qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq28 _ (fun i => qq2
                    (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool) qq38 qq37 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ U _ (fun i => qq5 (qq10.run (qq16.run
                    (qq25.run i)))) qq33 qq32 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ U _ (fun i => qq5 (qq10.run (qq16.run (qq25.run i)))) qq40 qq32 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.1.2 ≃ ρ.1.2) (HEquiv U U) _ q _ (fun i => qq11 (qq16.run (qq25.run i))) qq41 (Rep.reidx (Rep.reidx qq12 qq16) qq25) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv U U) _ p _
                    (fun i => qq17 (qq25.run i)) qq42 (Rep.reidx qq18 qq25) :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 U U U q p) _ qq43 :); have qq45 := (@Transfer.Prog.models_push qq25.stage
                    ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty U) (p * q) (fun i => ⟨PUnit.unit, qq5 (qq10.run (qq16.run (qq25.run i)))⟩) (fun i =>
                    Equiv.trans (qq11 (qq16.run (qq25.run i))) (qq17 (qq25.run i))) qq33 qq44 :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 U (p * q)) _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) qq4 _ U _ (fun i => qq5 (qq10.run (qq16.run (qq25.run i)))) qq31 qq32 :); have qq48 := (@Transfer.Prog.models_push qq25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm
                    (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty R) U) qq29 (fun i => ⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run
                    (qq25.run i)))⟩, qq5 (qq10.run (qq16.run (qq25.run i)))⟩) (fun i => Equiv.arrowCongr (Equiv.trans (qq11 (qq16.run (qq25.run i))) (qq17 (qq25.run i))) (Equiv.refl Bool)) qq47 qq46 :);
                    have qq49 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R qq29) _ qq48 :); have qq51 := (@Transfer.Prog.models_push qq25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) qq50
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty qq28) qq28) (align qq29) (fun i => ⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run
                    (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (qq2 (qq10.run (qq16.run
                    (qq25.run i))))) (Equiv.arrowCongr (Equiv.trans (qq11 (qq16.run (qq25.run i))) (qq17 (qq25.run i))) (Equiv.refl Bool))) qq39 qq49 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.1.2) qq28 _ x _ qq26 qq51 qq27 :); have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq28 qq28 (align qq29) x) _ qq52 :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 U q) _
                    (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq33 (Rep.reidx (Rep.reidx qq12 qq16) qq25)) :); have qq57 := (@Transfer.Prog.models_push qq25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                    (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty R) U) (sew q) (fun i =>
                    ⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run (qq25.run i)))⟩, qq5 (qq10.run (qq16.run (qq25.run i)))⟩) (fun i => Equiv.arrowCongr (qq11 (qq16.run (qq25.run i))) (Equiv.refl Bool)) qq47 qq56 :);
                    have qq58 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R (sew q)) _ qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq28 _ (fun i => qq2 (qq10.run (qq16.run (qq25.run i))) → qq5
                    (qq10.run (qq16.run (qq25.run i))) → Bool) qq39 qq37 :); have qq60 := (@Transfer.Prog.models_push qq25.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) qq50 (Transfer.Prog.push
                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty qq28) qq28) qq28) (align
                    (sew q)) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, qq2
                    (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (qq2 (qq10.run (qq16.run (qq25.run i))))) (Equiv.arrowCongr (qq11 (qq16.run (qq25.run i)))
                    (Equiv.refl Bool))) qq59 qq58 :); have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 U p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq33 (Rep.reidx qq18 qq25)) :);
                    have qq62 := (@Transfer.Prog.models_push qq25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty R) U) (sew p) (fun i => ⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run (qq25.run i)))⟩, qq5 (qq10.run (qq16.run (qq25.run i)))⟩) (fun i => Equiv.arrowCongr
                    (qq17 (qq25.run i)) (Equiv.refl Bool)) qq47 qq61 :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R (sew p)) _ qq62 :); have qq64 := (@Transfer.Prog.models_push qq25.stage
                    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) qq50 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) qq50
                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type) qq4 Transfer.Prog.empty qq28) qq28) qq28) (align (sew q))) (align (sew p)) (fun i => ⟨⟨⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, qq2 (qq10.run (qq16.run
                    (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, Equiv.arrowCongr (Equiv.refl (qq2 (qq10.run (qq16.run
                    (qq25.run i))))) (Equiv.arrowCongr (qq11 (qq16.run (qq25.run i))) (Equiv.refl Bool))⟩) (fun i => Equiv.arrowCongr (Equiv.refl (qq2 (qq10.run (qq16.run (qq25.run i))))) (Equiv.arrowCongr (qq17 (qq25.run i))
                    (Equiv.refl Bool))) qq60 qq63 :); have qq65 := (@Transfer.Prog.models_push qq25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) qq50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty qq28) qq28) qq54 (fun i => ⟨⟨PUnit.unit, qq2 (qq10.run (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩, qq2 (qq10.run
                    (qq16.run (qq25.run i))) → qq5 (qq10.run (qq16.run (qq25.run i))) → Bool⟩) (fun i => Equiv.trans (Equiv.arrowCongr (Equiv.refl (qq2 (qq10.run (qq16.run (qq25.run i))))) (Equiv.arrowCongr (qq11 (qq16.run (qq25.run i)))
                    (Equiv.refl Bool))) (Equiv.arrowCongr (Equiv.refl (qq2 (qq10.run (qq16.run (qq25.run i))))) (Equiv.arrowCongr (qq17 (qq25.run i)) (Equiv.refl Bool)))) qq39 (Transfer.Prog.rep_read _ _ _ _ _ qq55 _ qq64) :);
                    have qq66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq28 _ x _ qq26 qq65 qq27 :); have qq67 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq28 qq28 qq54 x) _ qq66 :);
                    have qq68 := (Transfer.tr_eq _ _ (HEquiv.eval (align qq29) x) (HEquiv.eval qq54 x) _ _ qq53 qq67 :); have qq71 := (fun (qq69 : ShelfModel.Sample) => @qqq0 (qq2 (qq10.run (qq16.run (qq25.run qq69)))) (qq5 (qq10.run
                    (qq16.run (qq25.run qq69)))) (qq11 (qq16.run (qq25.run qq69))) (qq17 (qq25.run qq69)) (qq26 qq69) :); (Transfer.doneBase qq25.stage _ (Transfer.finish _ _ qq68 qq71) :) :);
                    (Transfer.discharge _ _ qq28 _ _ qq24 qq73 :) :); (Transfer.discharge _ _ (HPerm U) _ _ qq15 qq74 :) :); (Transfer.discharge _ _ (HPerm U) _ _ qq9 qq75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1
                    (Type 1) Type) qq76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq78 :)
                  exact Transfer.doneClose _ _ qq80); clear U R ren_mul p q x; intro R U q p x); rfl

theorem single_rename (p : HPerm U) (i : U) (b : Packet R) :
    single (p i) b = ren p * single i b * (ren p)⁻¹ := by
  rw [← mul_inv_eq_iff_eq_mul]
  apply HEquiv.ext; intro x
  unfold ren; (suffices q0 : ∀ {R U : Type} (p : U ≃ U) (i : U) (b : R → Bool) (x : R → U → Bool), DFunLike.coe (Equiv.trans (Equiv.symm (Equiv.symm (Equiv.arrowCongr (Equiv.refl R) (Equiv.arrowCongr p (Equiv.refl Bool))))) (Core.flip
                 fun r j => if j = DFunLike.coe p i then b r else false)) x = DFunLike.coe (Equiv.trans (Core.flip fun r j => if j = i then b r else false) (Equiv.arrowCongr (Equiv.refl R) (Equiv.arrowCongr p (Equiv.refl Bool)))) x from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q4 := GermKit.U.standard Type
                  let q31 := Tape U R
                  let q32 := single (HEquiv.eval p i) b
                  let q33 : (NSA.Obj.El (HPerm q31)) := align (sew p)
                  let q34 := q33⁻¹⁻¹
                  let q35 := q32 * q34
                  let q51 := HEquiv q31 q31
                  have q89 := fun (q58 : ShelfModel.Stage) => have q87 := (fun (q59 : ShelfModel.Sample → Type) (q60 : Rep q58 U q59) => have q86 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → q59 (q61.run i))
                    (q63 : Rep q61.stage (HEquiv.eval p i) q62) => have q84 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q61.stage R q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q64
                    (@Transfer.Prog.models_empty q61.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q66 (@Transfer.tr_std q61.stage Type Bool) :); have q68 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q83 := (fun (q69 : Reidx q61.stage) (q70 : (i : ShelfModel.Sample) → q64 (q69.run i) → Bool) (q71 : Rep q69.stage b q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q4 _ U _ (fun i => q59 (q61.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q60 q61) q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q64
                    (q69.run i)) q72 (Rep.reidx q65 q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ (HEquiv.eval p i) _ (fun i => q62 (q69.run i)) q73 (Rep.reidx q63 q69) :); have q75 := (Transfer.Prog.models_push _
                    (fun ρ => ρ.1.2 → Bool) (Packet R) _ b _ q70 q74 q71 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q64 (q69.run i)) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q65 q69) :);
                    have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q59 (q61.run (q69.run i)) → Bool) q76 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q72
                    (@Transfer.tr_std _ Type Bool))) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q64 (q69.run i) → q59
                    (q61.run (q69.run i)) → Bool) (@Transfer.Prog.models_empty q69.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q64 (q69.run i) → q59 (q61.run (q69.run i)) → Bool) q79 q78 :);
                    have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q80 :); have q82 := (@Transfer.Prog.fits q69.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm
                    (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r j => if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R)
                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R)
                    (HEquiv.eval p i)) b) (HPerm q31) (fun i => ⟨⟨⟨⟨PUnit.unit, q59 (q61.run (q69.run i))⟩, q64 (q69.run i)⟩, q62 (q69.run i)⟩, q70 i⟩) q75 q81 :); (Transfer.doneBase q69.stage _ q82 :) :); (Transfer.discharge _ _
                    (Packet R) _ _ q68 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage (Type 1) Type) q84 :) :); (Transfer.discharge _ _ _ _ _ q60 q86 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 1) Type) q87 :)
                  let q104 := q33 * single i b
                  have q136 := fun (q105 : ShelfModel.Stage) => have q134 := (fun (q106 : ShelfModel.Sample → Type) (q107 : Rep q105 U q106) => have q133 := (fun (q108 : Reidx q105) (q109 : (i : ShelfModel.Sample) → q106 (q108.run i))
                    (q110 : Rep q108.stage i q109) => have q131 := (fun (q111 : ShelfModel.Sample → Type) (q112 : Rep q108.stage R q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q111
                    (@Transfer.Prog.models_empty q108.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q113 (@Transfer.tr_std q108.stage Type Bool) :);
                    have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q114 :); have q130 := (fun (q116 : Reidx q108.stage) (q117 : (i : ShelfModel.Sample) → q111 (q116.run i) → Bool) (q118 : Rep q116.stage b q117) =>
                    have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q106 (q108.run (q116.run i))) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx (Rep.reidx q107 q108) q116) :);
                    have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q111 (q116.run i)) q119 (Rep.reidx q112 q116) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ (fun i => q109
                    (q116.run i)) q120 (Rep.reidx q110 q116) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Packet R) _ b _ q117 q121 q118 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _
                    (fun i => q111 (q116.run i)) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx q112 q116) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q106 (q108.run
                    (q116.run i)) → Bool) q123 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q119 (@Transfer.tr_std _ Type Bool))) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q111 (q116.run i) → q106 (q108.run (q116.run i)) → Bool) (@Transfer.Prog.models_empty q116.stage) q125 :);
                    have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q111 (q116.run i) → q106 (q108.run (q116.run i)) → Bool) q126 q125 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 ≃ ρ.2) _ _ q127 :); have q129 := (@Transfer.Prog.fits q116.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip
                    fun r j => if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                    (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) i) b) (HPerm q31) (fun i => ⟨⟨⟨⟨PUnit.unit, q106 (q108.run
                    (q116.run i))⟩, q111 (q116.run i)⟩, q109 (q116.run i)⟩, q117 i⟩) q122 q128 :); (Transfer.doneBase q116.stage _ q129 :) :); (Transfer.discharge _ _ (Packet R) _ _ q115 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _
                    (@Transfer.tr_std q108.stage (Type 1) Type) q131 :) :); (Transfer.discharge _ _ _ _ _ q107 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 (Type 1) Type) q134 :)
                  have q159 := fun (q1 : ShelfModel.Stage) => have q157 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q155 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) =>
                    have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5 q7 q6 :);
                    have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q154 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5 (q10.run i) ≃ q5 (q10.run i)) (q12 : Rep q10.stage p q11) =>
                    have q152 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q5 (q10.run (q13.run i))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q10.run
                    (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q16
                    (@Transfer.tr_std q13.stage Type Bool) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q151 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q10.run (q13.run
                    (q19.run i))) → Bool) (q21 : Rep q19.stage b q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q10.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                    (Rep.reidx (Rep.reidx q3 q10) q13) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q10.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                    (Rep.reidx q6 q10) q13) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q23 (@Transfer.tr_std q19.stage Type Bool) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 (q10.run (q13.run (q19.run i))) → Bool) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q26 :); have q150 := (fun (q28 : Reidx q19.stage) (q29 : (i : ShelfModel.Sample) → q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool)
                    (q30 : Rep q28.stage x q29) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q19) q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q10.run (q13.run (q19.run
                    (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q37 (@Transfer.tr_std q28.stage Type Bool) :);
                    have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q13) q19) q28 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q4 _ R _ (fun i => q2 (q10.run (q13.run (q19.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 (q10.run
                    (q13.run (q19.run (q28.run i)))) → Bool) q41 q39 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q2 (q10.run
                    (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool) (@Transfer.Prog.models_empty q28.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q2
                    (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool) q44 q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) _ p _ (fun i => q11 (q13.run (q19.run
                    (q28.run i)))) q37 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q11 q12 q13) q19) q28) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 U p) _ q46 :);
                    have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q10.run (q13.run (q19.run (q28.run i))))) q41 q36 :); have q49 := (@Transfer.Prog.models_push q28.stage
                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type) q4 Transfer.Prog.empty R) U) (sew p) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q28.run i))))⟩, q5 (q10.run (q13.run (q19.run (q28.run i))))⟩) (fun i => Equiv.arrowCongr (q11 (q13.run (q19.run
                    (q28.run i)))) (Equiv.refl Bool)) q48 q47 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R (sew p)) _ q49 :); have q52 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                    (fun ρ => ρ.1.2 ≃ ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q33 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run
                    (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl
                    (q2 (q10.run (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run i)))) (Equiv.refl Bool))) q45 q50 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@hsymm._proof_1 q31 q31 q33) _ q52 :); have q54 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) (q33⁻¹) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2
                    (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩) (fun i => Equiv.symm (Equiv.arrowCongr (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11
                    (q13.run (q19.run (q28.run i)))) (Equiv.refl Bool)))) q45 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsymm._proof_1 q31 q31 (q33⁻¹)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) q4 _ q31 _ (fun i => q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool) q45 q43 :); have q57 := (@Transfer.Prog.models_push q28.stage
                    ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                    Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q31) q34 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run
                    (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run
                    (q28.run i)))) → Bool⟩) (fun i => Equiv.symm (Equiv.symm (Equiv.arrowCongr (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run i))))
                    (Equiv.refl Bool))))) q56 q55 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q10.run (q13.run (q19.run (q28.run i))))) q37 q36 :); have q91 := (Rep.reidx (@Rep.reidx _ _ _ p _
                    (@Rep.reidx _ _ _ p q11 q12 q13) q19) q28 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) _ p _ (fun i => q11 (q13.run (q19.run (q28.run i)))) q90 q91 :);
                    have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ i _ (fun i => q14 (q19.run (q28.run i))) q92 (Rep.reidx (Rep.reidx q15 q19) q28) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@HEquiv.eval._proof_1 U U p i) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q10.run (q13.run (q19.run (q28.run i))))) q37 q40 :);
                    have q96 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type) q4 Transfer.Prog.empty U) R) (HEquiv.eval p i) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q13.run (q19.run (q28.run i))))⟩, q2 (q10.run (q13.run (q19.run (q28.run i))))⟩) (fun i => DFunLike.coe (q11 (q13.run (q19.run
                    (q28.run i)))) (q14 (q19.run (q28.run i)))) q95 q94 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Packet R) _ b _ (fun i => q20 (q28.run i)) q96 (@Rep.reidx _ _ _ b q20 q21 q28) :);
                    have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q97 :); have q99 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2))
                    (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q31) q34) q32 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run
                    (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run
                    (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, Equiv.symm (Equiv.symm (Equiv.arrowCongr (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run
                    (q28.run i)))) (Equiv.refl Bool))))⟩) (fun i => Core.flip fun r j => if j = DFunLike.coe (q11 (q13.run (q19.run (q28.run i)))) (q14 (q19.run (q28.run i))) then q20 (q28.run i) r else false) q57 q98 :);
                    have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q31 q31 q31 q34 q32) _ q99 :); have q101 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q51
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q35 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5
                    (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩) (fun i => Equiv.trans (Equiv.symm (Equiv.symm (Equiv.arrowCongr
                    (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run i)))) (Equiv.refl Bool))))) (Core.flip fun r j => if j = DFunLike.coe (q11 (q13.run (q19.run (q28.run i))))
                    (q14 (q19.run (q28.run i))) then q20 (q28.run i) r else false)) q45 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ x _ q29 q101 q30 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@HEquiv.eval._proof_1 q31 q31 q35 x) _ q102 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ _ _ U _ i _ _ q95
                    (Rep.reidx (Rep.reidx q15 q19) q28)) (@Rep.reidx _ _ _ b q20 q21 q28)) :); have q138 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q51
                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type) q4 Transfer.Prog.empty q31) q31) q31) (single i b) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run
                    (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩) (fun i => Core.flip fun r j => if j = q14
                    (q19.run (q28.run i)) then q20 (q28.run i) r else false) q56 q137 :); have q139 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ =>
                    ρ.1.1.2 ≃ ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q31) (single i b)) q33 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run
                    (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run (q13.run (q19.run
                    (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, Core.flip fun r j => if j = q14 (q19.run (q28.run i)) then q20 (q28.run i) r else false⟩) (fun i => Equiv.arrowCongr (Equiv.refl (q2 (q10.run
                    (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run i)))) (Equiv.refl Bool))) q138 q50 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q31 q31 q31
                    (single i b) q33) _ q139 :); have q141 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q51 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q31) q31) q104 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩, q2 (q10.run
                    (q13.run (q19.run (q28.run i)))) → q5 (q10.run (q13.run (q19.run (q28.run i)))) → Bool⟩) (fun i => Equiv.trans (Core.flip fun r j => if j = q14 (q19.run (q28.run i)) then q20 (q28.run i) r else false) (Equiv.arrowCongr
                    (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run i)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run i)))) (Equiv.refl Bool)))) q45 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.1.2) q31 _ x _ q29 q141 q30 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q31 q31 q104 x) _ q142 :); have q144 := (Transfer.tr_eq _ _ (HEquiv.eval q35 x)
                    (HEquiv.eval q104 x) _ _ q103 q143 :); have q148 : (∀ (q145 : ShelfModel.Sample), DFunLike.coe (Equiv.trans (Equiv.symm (Equiv.symm (Equiv.arrowCongr (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run q145))))))
                                                             (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run q145)))) (Equiv.refl Bool))))) (Core.flip fun r j => if j = DFunLike.coe (q11 (q13.run (q19.run (q28.run q145)))) (q14 (q19.run
                                                             (q28.run q145))) then q20 (q28.run q145) r else false)) (q29 q145) = DFunLike.coe (Equiv.trans (Core.flip fun r j => if j = q14 (q19.run (q28.run q145)) then q20
                                                             (q28.run q145) r else false) (Equiv.arrowCongr (Equiv.refl (q2 (q10.run (q13.run (q19.run (q28.run q145)))))) (Equiv.arrowCongr (q11 (q13.run (q19.run (q28.run q145))))
                                                             (Equiv.refl Bool)))) (q29 q145)) := (fun (q145 : ShelfModel.Sample) => let q146 := (q13.run (q19.run (q28.run q145)) :); (@q0 (q2 (q10.run q146)) (q5 (q10.run q146)) (q11 q146)
                    (q14 (q19.run (q28.run q145))) (q20 (q28.run q145)) (q29 q145) :) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q144 q148) :) :); (Transfer.discharge _ _ q31 _ _ q27 q150 :) :); (Transfer.discharge _ _
                    (Packet R) _ _ q18 q151 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q10) q152 :) :); (Transfer.discharge _ _ (HPerm U) _ _ q9 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                    (Type 1) Type) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q157 :)
                  exact Transfer.doneClose _ _ q159); clear U R single_rename p i b x; intro R U p i b x); funext; simp [Equiv.arrowCongr_apply,Equiv.symm_apply_eq]

def mask (S : HFinset U) (a : Tape U R) : Tape U R :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset (delta% ρ.2)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Bool)) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool) (fun ρ r i => if i ∈ (delta% (delta% ρ.1).2) then (delta% ρ.2) r i else false) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) → Bool) (Tape U R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset
    (delta% ρ.2)) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R) U) S) a) (Tape U R) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q10 (@Transfer.tr_std q4.stage Type Bool) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q26 := (fun (q7 : ShelfModel.Sample → Type)
         (q8 : Rep q4.stage R q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q4.run i) → Bool) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q25 := (fun (q15 : Reidx q4.stage)
         (q16 : (i : ShelfModel.Sample) → q7 (q15.run i) → q2 (q4.run (q15.run i)) → Bool) (q17 : Rep q15.stage a q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ R _ (fun i => q7 (q15.run i))
         (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q4.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q3 q4) q15) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ S _ (fun i => q5 (q15.run i)) q19 (Rep.reidx q6 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool)
         (Tape U R) _ a _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q2 (q4.run (q15.run i)) → Bool) q18 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15)) (@Transfer.tr_std _ Type Bool))) :);
         have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) × (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ =>
         ρ.1.1.1.2 → ρ.1.1.2 → Bool) (fun ρ r i => if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) (Tape U R) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty R) U) S) a) (Tape U R) (fun i => ⟨⟨⟨⟨PUnit.unit, q7 (q15.run i)⟩, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q16 i⟩) q21 q23 :); (Transfer.doneBase q15.stage _ q24 :) :);
         (Transfer.discharge _ _ (Tape U R) _ _ q14 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q26 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
       exact Transfer.doneClose _ _ q32))

def flipIn (S : HFinset U) (a : Tape U R) : HPerm (Tape U R) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset (delta% (delta% ρ.1).2)) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool)) (fun ρ => Equiv.Perm
    ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Bool)) (fun ρ => Core.flip fun r i => if i ∈ (delta% (delta% ρ.1).2) then (delta% ρ.2) r i else false) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool) (Tape U R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    Finset (delta% (delta% ρ.1).2)) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) S) a)
    (HPerm (Tape U R)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q33 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i))) (q7 : Rep q5.stage S q6) =>
         have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i =>
         Bool) q11 (@Transfer.tr_std q5.stage Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q31 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q5.stage R q8) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2
         (q5.run i) → Bool) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q30 := (fun (q16 : Reidx q5.stage) (q17 : (i : ShelfModel.Sample) → q8 (q16.run i) → q2 (q5.run (q16.run i)) → Bool)
         (q18 : Rep q16.stage a q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q5) q16) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q8 (q16.run i)) q19 (Rep.reidx q9 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q6 (q16.run i)) q20
         (Rep.reidx q7 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) (Tape U R) _ a _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q8 (q16.run i))
         (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q9 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q5.run (q16.run i)) → Bool) q23 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q19 (@Transfer.tr_std _ Type Bool))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
         (Tape U R) _ (fun i => q8 (q16.run i) → q2 (q5.run (q16.run i)) → Bool) (@Transfer.Prog.models_empty q16.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tape U R) _ (fun i => q8 (q16.run i) → q2
         (q5.run (q16.run i)) → Bool) q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q29 := (@Transfer.Prog.fits q16.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) (Tape U R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) S) a) (HPerm (Tape U R)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q16.run i))⟩, q8 (q16.run i)⟩, q6
         (q16.run i)⟩, q17 i⟩) q22 q28 :); (Transfer.doneBase q16.stage _ q29 :) :); (Transfer.discharge _ _ (Tape U R) _ _ q15 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q31 :) :);
         (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) q33 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
       exact Transfer.doneClose _ _ q37))

theorem flipIn_apply (S : HFinset U) (a x : Tape U R) :
    flipIn S a x = flip (mask S a) x := by (suffices q0 : ∀ {R U : Type} (S : Finset U) (a x : R → U → Bool), Eq (α := R → U → Bool) (DFunLike.coe (F := (R → U → Bool) ≃ (R → U → Bool)) (β := fun (x : R → U → Bool) => R → U → Bool)
                                              (Core.flip fun (r : R) (i : U) => if i ∈ S then a r i else false) x : R → U → Bool) (DFunLike.coe (F := (R → U → Bool) ≃ (R → U → Bool)) (β := fun (x : R → U → Bool) => R → U → Bool) (Core.flip
                                              fun (r : R) (i : U) => if i ∈ S then a r i else false) x : R → U → Bool) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q4 := GermKit.U.standard Type
                                               let q14 := Packet U
                                               let q20 := Tape U R
                                               have q73 := fun (q38 : ShelfModel.Stage) => have q71 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 U q39) => have q69 := (fun (q41 : Reidx q38) (q42 : (i : ShelfModel.Sample) → Finset
                                                 (q39 (q41.run i))) (q43 : Rep q41.stage S q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q39 (q41.run i)) (@Transfer.Prog.models_empty q41.stage)
                                                 (Rep.reidx q40 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q47 (@Transfer.tr_std q41.stage Type Bool) :);
                                                 have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q67 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage R q44) =>
                                                 have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q44 (@Transfer.Prog.models_empty q41.stage) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _
                                                 (fun i => q39 (q41.run i) → Bool) q46 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q66 := (fun (q52 : Reidx q41.stage)
                                                 (q53 : (i : ShelfModel.Sample) → q44 (q52.run i) → q39 (q41.run (q52.run i)) → Bool) (q54 : Rep q52.stage a q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i =>
                                                 q39 (q41.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q40 q41) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q44
                                                 (q52.run i)) q55 (Rep.reidx q45 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q42 (q52.run i)) q56 (Rep.reidx q43 q52) :);
                                                 have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q20 _ a _ q53 q57 q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q44
                                                 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q45 q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q39 (q41.run
                                                 (q52.run i)) → Bool) q59 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q55 (@Transfer.tr_std _ Type Bool))) :); have q61 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q44 (q52.run i) → q39 (q41.run (q52.run i)) → Bool)
                                                 (@Transfer.Prog.models_empty q52.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q44 (q52.run i) → q39 (q41.run (q52.run i)) → Bool) q62 q61 :);
                                                 have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q63 :); have q65 := (@Transfer.Prog.fits q52.stage
                                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i =>
                                                 if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q20 (Transfer.Prog.push
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Type) q4 Transfer.Prog.empty U) R) S) a) (HPerm q20) (fun i => ⟨⟨⟨⟨PUnit.unit, q39 (q41.run (q52.run i))⟩, q44 (q52.run i)⟩, q42 (q52.run i)⟩, q53 i⟩) q58 q64 :);
                                                 (Transfer.doneBase q52.stage _ q65 :) :); (Transfer.discharge _ _ q20 _ _ q51 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q67 :) :);
                                                 (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q38 _ _ _ _ (@Transfer.Prog.models_push q38 (PUnit.{1}) _ q4 _ U _ q39 (@Transfer.Prog.models_empty q38) q40)) q69 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q71 :)
                                               let q81 := mask S a
                                               have q111 := fun (q82 : ShelfModel.Stage) => have q109 := (fun (q83 : ShelfModel.Sample → Type) (q84 : Rep q82 R q83) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q83
                                                 (@Transfer.Prog.models_empty q82) q84 :); have q107 := (fun (q85 : ShelfModel.Sample → Type) (q86 : Rep q82 U q85) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q85
                                                 (@Transfer.Prog.models_empty q82) q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q88 (@Transfer.tr_std q82 Type Bool) :);
                                                 have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q85 i → Bool) q87 q90 :);
                                                 have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q106 := (fun (q93 : Reidx q82) (q94 : (i : ShelfModel.Sample) → q83 (q93.run i) → q85 (q93.run i) → Bool)
                                                 (q95 : Rep q93.stage q81 q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q85 (q93.run i)) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q86 q93) :);
                                                 have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q83 (q93.run i)) q96 (Rep.reidx q84 q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 ρ.2 → ρ.1.2 → Bool) q20 _ q81 _ q94 q97 q95 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q83 (q93.run i)) (@Transfer.Prog.models_empty q93.stage)
                                                 (Rep.reidx q84 q93) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q85 (q93.run i) → Bool) q99 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q96 (@Transfer.tr_std _ Type Bool))) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :);
                                                 have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q83 (q93.run i) → q85 (q93.run i) → Bool) (@Transfer.Prog.models_empty q93.stage) q101 :);
                                                 have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q83 (q93.run i) → q85 (q93.run i) → Bool) q102 q101 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 ≃ ρ.2) _ _ q103 :); have q105 := (@Transfer.Prog.fits q93.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.2 → ρ.1.1.2 → Bool))
                                                 (fun ρ => Core.flip ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 → Bool) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) q81) (HPerm q20) (fun i => ⟨⟨⟨PUnit.unit, q85 (q93.run i)⟩, q83 (q93.run i)⟩, q94 i⟩) q98 q104 :);
                                                 (Transfer.doneBase q93.stage _ q105 :) :); (Transfer.discharge _ _ q20 _ _ q92 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 (Type 1) Type) q107 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 (Type 1) Type) q109 :)
                                               have q143 := fun (q112 : ShelfModel.Stage) => have q141 := (fun (q113 : ShelfModel.Sample → Type) (q114 : Rep q112 U q113) => have q139 := (fun (q115 : Reidx q112)
                                                 (q116 : (i : ShelfModel.Sample) → Finset (q113 (q115.run i))) (q117 : Rep q115.stage S q116) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q113 (q115.run i))
                                                 (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q114 q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q121
                                                 (@Transfer.tr_std q115.stage Type Bool) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q137 := (fun (q118 : ShelfModel.Sample → Type)
                                                 (q119 : Rep q115.stage R q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q118 (@Transfer.Prog.models_empty q115.stage) q119 :);
                                                 have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q113 (q115.run i) → Bool) q120 q123 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 → ρ.2) _ _ q124 :); have q136 := (fun (q126 : Reidx q115.stage) (q127 : (i : ShelfModel.Sample) → q118 (q126.run i) → q113 (q115.run (q126.run i)) → Bool)
                                                 (q128 : Rep q126.stage a q127) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q118 (q126.run i)) (@Transfer.Prog.models_empty q126.stage)
                                                 (Rep.reidx q119 q126) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q113 (q115.run (q126.run i))) q129 (Rep.reidx (Rep.reidx q114 q115) q126) :);
                                                 have q131 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ S _ (fun i => q116 (q126.run i)) q130 (Rep.reidx q117 q126) :); have q132 := (Transfer.Prog.models_push _
                                                 (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q20 _ a _ q127 q131 q128 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q113 (q115.run (q126.run i)) → Bool) q129
                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q126.stage) (Rep.reidx
                                                 (Rep.reidx q114 q115) q126)) (@Transfer.tr_std _ Type Bool))) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q133 :); have q135 := (@Transfer.Prog.fits q126.stage
                                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) × (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) (fun ρ r i => if i ∈ ρ.1.2 then ρ.2 r i else false)
                                                 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                 Finset ρ.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) U) S) a) q20 (fun i =>
                                                 ⟨⟨⟨⟨PUnit.unit, q118 (q126.run i)⟩, q113 (q115.run (q126.run i))⟩, q116 (q126.run i)⟩, q127 i⟩) q132 q134 :); (Transfer.doneBase q126.stage _ q135 :) :);
                                                 (Transfer.discharge _ _ q20 _ _ q125 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115.stage (Type 1) Type) q137 :) :); (Transfer.discharge _ _ (HFinset U) _ _
                                                 (@Transfer.Prog.rep_readType q112 _ _ _ _ (@Transfer.Prog.models_push q112 (PUnit.{1}) _ q4 _ U _ q113 (@Transfer.Prog.models_empty q112) q114)) q139 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 1) Type) q141 :)
                                               have q163 := fun (q1 : ShelfModel.Stage) => have q161 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q159 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) =>
                                                 have q157 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Finset (q5 (q7.run i))) (q9 : Rep q7.stage S q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _
                                                 (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q7.run i))
                                                 (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q11 (@Transfer.tr_std q7.stage Type Bool) :);
                                                 have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q5 (q7.run i) → Bool) q10 q13 :);
                                                 have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q156 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run i)) → q5 (q7.run
                                                 (q17.run i)) → Bool) (q19 : Rep q17.stage a q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q7.run (q17.run i)))
                                                 (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q7.run (q17.run i)))
                                                 (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q6 q7) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q22
                                                 (@Transfer.tr_std q17.stage Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _
                                                 (fun i => q5 (q7.run (q17.run i)) → Bool) q21 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q155 := (fun (q27 : Reidx q17.stage)
                                                 (q28 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q27.run i))) → q5 (q7.run (q17.run (q27.run i))) → Bool) (q29 : Rep q27.stage x q28) => have q30 := (Transfer.Prog.models_push _
                                                 (fun ρ => Type) q4 _ R _ (fun i => q2 (q7.run (q17.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q27) :);
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q7.run (q17.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx
                                                 (Rep.reidx q6 q7) q17) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q27.stage Type Bool) :);
                                                 have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q14 _ (fun i => q5 (q7.run (q17.run
                                                 (q27.run i))) → Bool) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => q2
                                                 (q7.run (q17.run (q27.run i))) → q5 (q7.run (q17.run (q27.run i))) → Bool) (@Transfer.Prog.models_empty q27.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _
                                                 (fun i => q2 (q7.run (q17.run (q27.run i))) → q5 (q7.run (q17.run (q27.run i))) → Bool) q36 q35 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q7.run
                                                 (q17.run (q27.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q27) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q8 (q17.run
                                                 (q27.run i))) q74 (Rep.reidx (Rep.reidx q9 q17) q27) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q20 _ a _ (fun i => q18 (q27.run i)) q75
                                                 (Rep.reidx q19 q27) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q76 :); have q78 := (@Transfer.Prog.models_push q27.stage
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q20 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Type) q4 Transfer.Prog.empty q20) q20) (flipIn S a) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run i))) → q5 (q7.run (q17.run (q27.run i))) → Bool⟩, q2 (q7.run (q17.run
                                                 (q27.run i))) → q5 (q7.run (q17.run (q27.run i))) → Bool⟩) (fun i => Core.flip fun r i_1 => if i_1 ∈ q8 (q17.run (q27.run i)) then q18 (q27.run i) r i_1 else false) q37 q77 :);
                                                 have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ x _ q28 q78 q29 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q20 q20 (flipIn S a) x) _ q79 :);
                                                 have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q143) _ (@Transfer.Prog.models_push _ _ _ q20 _ a _ _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _
                                                 (@Transfer.Prog.models_push _ _ _ q4 _ U _ _ q30 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q17) q27)) (Rep.reidx (Rep.reidx q9 q17) q27)) (Rep.reidx q19 q27)) :);
                                                 have q145 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 → Bool) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) q81 (fun i => ⟨⟨PUnit.unit, q5 (q7.run (q17.run (q27.run i)))⟩, q2 (q7.run (q17.run (q27.run i)))⟩) (fun i r i_1 =>
                                                 if i_1 ∈ q8 (q17.run (q27.run i)) then q18 (q27.run i) r i_1 else false) q74 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q145 :);
                                                 have q147 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q20 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                 Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q20) q20) (flip q81) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q17.run (q27.run i))) → q5 (q7.run (q17.run
                                                 (q27.run i))) → Bool⟩, q2 (q7.run (q17.run (q27.run i))) → q5 (q7.run (q17.run (q27.run i))) → Bool⟩) (fun i => Core.flip fun r i_1 => if i_1 ∈ q8 (q17.run (q27.run i)) then q18
                                                 (q27.run i) r i_1 else false) q37 q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ x _ q28 q147 q29 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@HEquiv.eval._proof_1 q20 q20 (flip q81) x) _ q148 :); have q150 := (Transfer.tr_eq _ _ (HEquiv.eval (flipIn S a) x) (HEquiv.eval (flip q81) x) _ _ q80 q149 :); have q153 := (fun
                                                 (q151 : ShelfModel.Sample) => @q0 (q2 (q7.run (q17.run (q27.run q151)))) (q5 (q7.run (q17.run (q27.run q151)))) (q8 (q17.run (q27.run q151))) (q18 (q27.run q151)) (q28 q151) :);
                                                 (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q150 q153) :) :); (Transfer.discharge _ _ q20 _ _ q26 q155 :) :); (Transfer.discharge _ _ q20 _ _ q16 q156 :) :); (Transfer.discharge _ _
                                                 (HFinset U) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ U _ q5 (@Transfer.Prog.models_empty q1) q6)) q157 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q161 :)
                                               exact Transfer.doneClose _ _ q163); clear U R flipIn_apply S a x; intro R U S a x); rfl


def flipPart (s : IPred U) (a : Tape U R) : HPerm (Tape U R) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Prop)) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool)) (fun ρ => Equiv.Perm
    ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Bool)) (fun ρ => Core.flip fun r i => if (delta% (delta% ρ.1).2) i then (delta% ρ.2) r i else false) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool) (Tape U R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    (delta% (delta% ρ.1).2) → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) s) a)
    (HPerm (Tape U R)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q36 := (fun
         (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage s q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
         (Rep.reidx q3 q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q14 (@Transfer.tr_std q8.stage Type Bool) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
         have q34 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q8.stage R q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q11 (@Transfer.Prog.models_empty q8.stage) q12 :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q8.run i) → Bool) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q33 := (fun
         (q19 : Reidx q8.stage) (q20 : (i : ShelfModel.Sample) → q11 (q19.run i) → q2 (q8.run (q19.run i)) → Bool) (q21 : Rep q19.stage a q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run
         (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q8) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q11 (q19.run i)) q22 (Rep.reidx q12 q19) :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred U) _ s _ (fun i => q9 (q19.run i)) q23 (Rep.reidx q10 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool)
         (Tape U R) _ a _ q20 q24 q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q11 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q12 q19) :); have q27 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q8.run (q19.run i)) → Bool) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q22 (@Transfer.tr_std _ Type Bool))) :);
         have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tape U R) _ (fun i => q11 (q19.run i) → q2 (q8.run (q19.run i)) → Bool)
         (@Transfer.Prog.models_empty q19.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tape U R) _ (fun i => q11 (q19.run i) → q2 (q8.run (q19.run i)) → Bool) q29 q28 :);
         have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q19.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ =>
         Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if ρ.1.2 i then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool)
         (Tape U R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Type) q4 Transfer.Prog.empty U) R) s) a) (HPerm (Tape U R)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q19.run i))⟩, q11 (q19.run i)⟩, q9 (q19.run i)⟩, q20 i⟩) q25 q31 :); (Transfer.doneBase q19.stage _ q32 :) :);
         (Transfer.discharge _ _ (Tape U R) _ _ q18 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q34 :) :); (Transfer.discharge _ _ (IPred U) _ _ q7 q36 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
       exact Transfer.doneClose _ _ q39))

variable [Testable (Tape U R)] {X : Tape U R → V.Flag} (lx : Legal X)

include lx

theorem cost_single (p : HPerm U) (i : U) (b : Packet R) :
    cost X (single (p i) b) ≤ 6 * cost X (ren p) + 4 * cost X (single i b) := by
  rw [single_rename]
  apply (cost_comp lx _ _).trans
  rw [cost_inv lx]
  linarith only [cost_comp lx (ren p) (single i b)]

open IPred hiding cost
theorem cost_flip [G.Small U] (a : Tape U R) :
    cost X (flip a) ≤ Scale.sum (fun i => cost X (single i (column i a))) := by
  rw [show flip a = flipPart fullP a from by (suffices q0 : ∀ {x12 : Type}, ∀ {x13 : Type}, ∀ (x14 : x12 → x13 → Bool), @Eq ((x12 → x13 → Bool) ≃ (x12 → x13 → Bool)) (Core.flip x14) (@Core.flip x13 x12 (fun (r : x12) => fun (i : x13) =>
                                                @ite Bool ((fun x => True) i) (Classical.propDecidable ((fun x => True) i)) (x14 r i) false)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q4 := GermKit.U.standard Type
                                                 let q16 := Tape U R
                                                 have q46 := fun (q17 : ShelfModel.Stage) => have q44 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 R q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q18
                                                   (@Transfer.Prog.models_empty q17) q19 :); have q42 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q17 U q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q20
                                                   (@Transfer.Prog.models_empty q17) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q23 (@Transfer.tr_std q17 Type Bool) :);
                                                   have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q20 i → Bool) q22 q25 :);
                                                   have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q41 := (fun (q28 : Reidx q17) (q29 : (i : ShelfModel.Sample) → q18 (q28.run i) → q20 (q28.run i) → Bool)
                                                   (q30 : Rep q28.stage a q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q20 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q21 q28) :);
                                                   have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q18 (q28.run i)) q31 (Rep.reidx q19 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.2 → ρ.1.2 → Bool) q16 _ a _ q29 q32 q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q18 (q28.run i)) (@Transfer.Prog.models_empty q28.stage)
                                                   (Rep.reidx q19 q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q20 (q28.run i) → Bool) q34 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                   (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q31 (@Transfer.tr_std _ Type Bool))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
                                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q18 (q28.run i) → q20 (q28.run i) → Bool) (@Transfer.Prog.models_empty q28.stage) q36 :);
                                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q18 (q28.run i) → q20 (q28.run i) → Bool) q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                   ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.2 → ρ.1.1.2 → Bool))
                                                   (fun ρ => Core.flip ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 → Bool) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) a) (HPerm q16) (fun i => ⟨⟨⟨PUnit.unit, q20 (q28.run i)⟩, q18 (q28.run i)⟩, q29 i⟩) q33 q39 :);
                                                   (Transfer.doneBase q28.stage _ q40 :) :); (Transfer.discharge _ _ q16 _ _ q27 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q42 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q44 :)
                                                 have q88 := fun (q51 : ShelfModel.Stage) => have q86 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q51 U q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q52
                                                   (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q54 (@Transfer.tr_std q51 Type Prop) :);
                                                   have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q85 := (fun (q57 : Reidx q51) (q58 : (i : ShelfModel.Sample) → q52 (q57.run i) → Prop) (q59 : Rep q57.stage
                                                   (I := IPred U) (α := fun (i : ShelfModel.Sample) => q52 (q57.run i) → Prop) fullP q58) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q52 (q57.run i))
                                                   (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q53 q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q63
                                                   (@Transfer.tr_std q57.stage Type Bool) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q83 := (fun (q60 : ShelfModel.Sample → Type)
                                                   (q61 : Rep q57.stage R q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q60 (@Transfer.Prog.models_empty q57.stage) q61 :); have q66 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q4 _ (Packet U) _ (fun i => q52 (q57.run i) → Bool) q62 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q82 := (fun
                                                   (q68 : Reidx q57.stage) (q69 : (i : ShelfModel.Sample) → q60 (q68.run i) → q52 (q57.run (q68.run i)) → Bool) (q70 : Rep q68.stage a q69) => have q71 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q4 _ U _ (fun i => q52 (q57.run (q68.run i))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx (Rep.reidx q53 q57) q68) :); have q72 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q4 _ R _ (fun i => q60 (q68.run i)) q71 (Rep.reidx q61 q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred U) _ fullP _ (fun i => q58
                                                   (q68.run i)) q72 (Rep.reidx q59 q68) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q16 _ a _ q69 q73 q70 :); have q75 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) q4 _ R _ (fun i => q60 (q68.run i)) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q61 q68) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                   (Packet U) _ (fun i => q52 (q57.run (q68.run i)) → Bool) q75 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q71 (@Transfer.tr_std _ Type Bool))) :);
                                                   have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q60 (q68.run i) → q52 (q57.run
                                                   (q68.run i)) → Bool) (@Transfer.Prog.models_empty q68.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q60 (q68.run i) → q52 (q57.run
                                                   (q68.run i)) → Bool) q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q68.stage
                                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i =>
                                                   if ρ.1.2 i then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q16 (Transfer.Prog.push
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                   Type) q4 Transfer.Prog.empty U) R) fullP) a) (HPerm q16) (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q57.run (q68.run i))⟩, q60 (q68.run i)⟩, q58 (q68.run i)⟩, q69 i⟩) q74 q80 :);
                                                   (Transfer.doneBase q68.stage _ q81 :) :); (Transfer.discharge _ _ q16 _ _ q67 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage (Type 1) Type) q83 :) :);
                                                   (Transfer.discharge _ _ (IPred U) _ _ q56 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q86 :)
                                                 have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q99 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5
                                                   (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q8 (@Transfer.tr_std q1 Type Bool) :);
                                                   have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 i → Bool) q7 q10 :);
                                                   have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q98 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) → Bool)
                                                   (q15 : Rep q13.stage a q14) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :);
                                                   have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q13.run i)) q47 (Rep.reidx q3 q13) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.2 → ρ.1.2 → Bool) q16 _ a _ q14 q48 q15 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q49 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@fullP._proof_1 U) _ q47 :); have q90 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push
                                                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) fullP (fun i => ⟨⟨PUnit.unit, q5 (q13.run i)⟩, q2 (q13.run i)⟩)
                                                   (fun i x => True) q48 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q16 _ a _ q14 q90 q15 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (Transfer.doneClose _ _ q88) _ q91 :); have q93 := (Transfer.tr_eq _ _ (flip a) (flipPart fullP a) _ _ q50 q92 :); have q96 := (fun (q94 : ShelfModel.Sample) => @q0 (q2 (q13.run q94)) (q5
                                                   (q13.run q94)) (q14 q94) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q93 q96) :) :); (Transfer.discharge _ _ q16 _ _ q12 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                   (@Transfer.tr_std q1 (Type 1) Type) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q101 :)
                                                 exact Transfer.doneClose _ _ q103); rename_i qc1 qc0; clear U R qc1 X lx cost_flip qc0 a; intro R U a); simp]
  refine cost_sections (lg := by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
                                   (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if ρ.1.2 i then ρ.2 r i else false) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ =>
    ρ.1.2 → ρ.1.1.2 → Bool) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) J) ‹Plot x›) (legal_auto a J)))
    (lh := by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r j =>
                if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) R) J) ‹Plot x›) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ r => ρ.1.2 r ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) (fun ρ =>
    ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) (Tape U R) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty R) U) a) J) ‹Plot x›)))) lx (fun s => flipPart s a) _ ?_ (fun _ _ => single_single ..) ?_
  · apply HEquiv.ext; intro; (suffices q0 : ∀ {x13 : Type}, ∀ {x14 : Type}, ∀ (x15 : x13 → x14 → Bool), ∀ (x16 : x13 → x14 → Bool), @Eq (x13 → x14 → Bool) (@DFunLike.coe ((x13 → x14 → Bool) ≃ (x13 → x14 → Bool)) (x13 → x14 → Bool) (fun x =>
                                x13 → x14 → Bool) _ (@Core.flip x14 x13 (fun (r : x13) => fun (i : x14) => @ite Bool ((fun x => False) i) (Classical.propDecidable ((fun x => False) i)) (x15 r i) false)) x16) (DFunLike.coe (Equiv.refl
                                (x13 → x14 → Bool)) x16) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 let q4 := GermKit.U.standard Type
                                 let q16 := Tape U R
                                 have q26 := @HEquiv.eval._proof_1 q16 q16 (flipPart emptyP a) qi1
                                 have q72 := fun (q35 : ShelfModel.Stage) => have q70 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q35 U q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q36
                                   (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q38 (@Transfer.tr_std q35 Type Prop) :);
                                   have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q69 := (fun (q41 : Reidx q35) (q42 : (i : ShelfModel.Sample) → q36 (q41.run i) → Prop) (q43 : Rep q41.stage (I := IPred U)
                                   (α := fun (i : ShelfModel.Sample) => q36 (q41.run i) → Prop) emptyP q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q36 (q41.run i))
                                   (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q37 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q47 (@Transfer.tr_std q41.stage Type Bool) :);
                                   have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q67 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage R q44) => have q46 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ R _ q44 (@Transfer.Prog.models_empty q41.stage) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q36 (q41.run i) → Bool) q46 q49 :);
                                   have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q66 := (fun (q52 : Reidx q41.stage) (q53 : (i : ShelfModel.Sample) → q44 (q52.run i) → q36 (q41.run (q52.run i)) → Bool)
                                   (q54 : Rep q52.stage a q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q36 (q41.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx
                                   (Rep.reidx q37 q41) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q44 (q52.run i)) q55 (Rep.reidx q45 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                   ρ.1.2 → Prop) (IPred U) _ emptyP _ (fun i => q42 (q52.run i)) q56 (Rep.reidx q43 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q16 _ a _ q53 q57 q54 :);
                                   have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q44 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q45 q52) :); have q60 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (Packet U) _ (fun i => q36 (q41.run (q52.run i)) → Bool) q59 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q55
                                   (@Transfer.tr_std _ Type Bool))) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q44
                                   (q52.run i) → q36 (q41.run (q52.run i)) → Bool) (@Transfer.Prog.models_empty q52.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q44 (q52.run i) → q36 (q41.run
                                   (q52.run i)) → Bool) q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q63 :); have q65 := (@Transfer.Prog.fits q52.stage
                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i =>
                                   if ρ.1.2 i then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q16 (Transfer.Prog.push
                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                   Type) q4 Transfer.Prog.empty U) R) emptyP) a) (HPerm q16) (fun i => ⟨⟨⟨⟨PUnit.unit, q36 (q41.run (q52.run i))⟩, q44 (q52.run i)⟩, q42 (q52.run i)⟩, q53 i⟩) q58 q64 :);
                                   (Transfer.doneBase q52.stage _ q65 :) :); (Transfer.discharge _ _ q16 _ _ q51 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage (Type 1) Type) q67 :) :); (Transfer.discharge _ _
                                   (IPred U) _ _ q40 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q70 :)
                                 have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q91 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5
                                   (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q8 (@Transfer.tr_std q1 Type Bool) :); have q10 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 i → Bool) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   ρ.1.2 → ρ.2) _ _ q11 :); have q90 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) → Bool) (q15 : Rep q13.stage a q14) => have q17 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ R _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run i))
                                   (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q6 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q18 (@Transfer.tr_std q13.stage Type Bool) :);
                                   have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 (q13.run i) → Bool) q17 q20 :);
                                   have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q89 := (fun (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → q2 (q13.run (q23.run i)) → q5 (q13.run
                                   (q23.run i)) → Bool) (q25 : Rep q23.stage qi1 q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q13.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
                                   (Rep.reidx (Rep.reidx q3 q13) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q13.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                                   (Rep.reidx q6 q13) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q28 (@Transfer.tr_std q23.stage Type Bool) :); have q30 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q5 (q13.run (q23.run i)) → Bool) q27 q30 :);
                                   have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q2 (q13.run (q23.run i)) → q5 (q13.run
                                   (q23.run i)) → Bool) (@Transfer.Prog.models_empty q23.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q2 (q13.run (q23.run i)) → q5 (q13.run
                                   (q23.run i)) → Bool) q33 q32 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@emptyP._proof_1 U) _ q28 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q13.run
                                   (q23.run i))) q28 (Rep.reidx (Rep.reidx q3 q13) q23) :); have q75 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push
                                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) emptyP (fun i => ⟨⟨PUnit.unit, q5 (q13.run (q23.run i))⟩, q2 (q13.run (q23.run i))⟩)
                                   (fun i x => False) q74 q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q16 _ a _ (fun i => q14 (q23.run i)) q75 (@Rep.reidx _ q16 _ a q14 q15 q23) :);
                                   have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q76 :); have q78 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
                                   (HEquiv q16 q16) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q16) q16) (flipPart emptyP a) (fun i =>
                                   ⟨⟨PUnit.unit, q2 (q13.run (q23.run i)) → q5 (q13.run (q23.run i)) → Bool⟩, q2 (q13.run (q23.run i)) → q5 (q13.run (q23.run i)) → Bool⟩) (fun (i : ShelfModel.Sample) => @Core.flip (q5 (q13.run (q23.run i)))
                                   (q2 (q13.run (q23.run i))) (fun (r : q2 (q13.run (q23.run i))) => fun (x56 : q5 (q13.run (q23.run i))) => @ite Bool False (Classical.propDecidable False) (q14 (q23.run i) r x56) false)) q34 q77 :);
                                   have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q16 _ qi1 _ q24 q78 q25 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q16) _ q33 :);
                                   have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q16 q16) _ 1 _ (fun i => Equiv.refl (q2 (q13.run (q23.run i)) → q5 (q13.run (q23.run i)) → Bool)) q34 q80 :);
                                   have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q16 _ qi1 _ q24 q81 q25 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q16 q16 1 qi1) _ q82 :);
                                   have q84 := (Transfer.tr_eq _ _ (HEquiv.eval (flipPart emptyP a) qi1) (HEquiv.eval 1 qi1) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q79) q83 :); have q87 := (fun (q85 : ShelfModel.Sample) => @q0 (q2
                                   (q13.run (q23.run q85))) (q5 (q13.run (q23.run q85))) (q14 (q23.run q85)) (q24 q85) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q84 q87) :) :); (Transfer.discharge _ _ q16 _ _ q22 q89 :) :);
                                   (Transfer.discharge _ _ q16 _ _ q12 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q93 :)
                                 exact Transfer.doneClose _ _ q95); rename_i qc2 qc1 qc0; clear U R qc2 X lx cost_flip qc1 a qc0; intro R U a _); funext; simp
  · intro s j k x
    (suffices q0 : ∀ {x16 : Type}, ∀ (x17 : x16 → Prop), ∀ (x18 : x16), (¬x17 x18) → ∀ {x20 : Type}, ∀ (x21 : x20 → x16 → Bool), ∀ (x22 : x20 → x16 → Bool), @And (@Eq (x20 → x16 → Bool) (@DFunLike.coe
       ((x20 → x16 → Bool) ≃ (x20 → x16 → Bool)) (x20 → x16 → Bool) (fun x => x20 → x16 → Bool) _ (@Core.flip x16 x20 (fun (r : x20) => fun (i : x16) => @ite Bool ((fun j => j = x18 ∨ x17 j) i) (Classical.propDecidable ((fun j =>
       j = x18 ∨ x17 j) i)) (x21 r i) false)) x22) (@DFunLike.coe ((x20 → x16 → Bool) ≃ (x20 → x16 → Bool)) (x20 → x16 → Bool) (fun x => x20 → x16 → Bool) _ (Core.flip fun r i => if x17 i then x21 r i else false) (@DFunLike.coe
       ((x20 → x16 → Bool) ≃ (x20 → x16 → Bool)) (x20 → x16 → Bool) (fun x => x20 → x16 → Bool) _ (Core.flip fun r j => if j = x18 then (fun r => x21 r x18) r else false) x22))) (@Eq (x20 → x16 → Bool) (@DFunLike.coe
       ((x20 → x16 → Bool) ≃ (x20 → x16 → Bool)) (x20 → x16 → Bool) (fun x => x20 → x16 → Bool) _ (@Core.flip x16 x20 (fun (r : x20) => fun (i : x16) => @ite Bool ((fun j => j = x18 ∨ x17 j) i) (Classical.propDecidable ((fun j =>
       j = x18 ∨ x17 j) i)) (x21 r i) false)) x22) (@DFunLike.coe ((x20 → x16 → Bool) ≃ (x20 → x16 → Bool)) (x20 → x16 → Bool) (fun x => x20 → x16 → Bool) _ (Core.flip fun r j => if j = x18 then (fun r => x21 r x18) r else false)
       (@DFunLike.coe ((x20 → x16 → Bool) ≃ (x20 → x16 → Bool)) (x20 → x16 → Bool) (fun x => x20 → x16 → Bool) _ (Core.flip fun r i => if x17 i then x21 r i else false) x22))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q29 := Packet U
        let q35 := Tape U R
        let q46 := flipPart (plus j s) a
        have q92 := fun (q55 : ShelfModel.Stage) => have q90 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q55 U q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q56 (@Transfer.Prog.models_empty q55) q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q58 (@Transfer.tr_std q55 Type Prop) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q89 := (fun
          (q61 : Reidx q55) (q62 : (i : ShelfModel.Sample) → q56 (q61.run i) → Prop) (q63 : Rep q61.stage (plus j s) q62) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q56 (q61.run i))
          (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q57 q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q67 (@Transfer.tr_std q61.stage Type Bool) :);
          have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q87 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q61.stage R q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q64
          (@Transfer.Prog.models_empty q61.stage) q65 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q56 (q61.run i) → Bool) q66 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q70 :); have q86 := (fun (q72 : Reidx q61.stage) (q73 : (i : ShelfModel.Sample) → q64 (q72.run i) → q56 (q61.run (q72.run i)) → Bool) (q74 : Rep q72.stage a q73) => have q75 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ U _ (fun i => q56 (q61.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q57 q61) q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q64
          (q72.run i)) q75 (Rep.reidx q65 q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred U) _ (plus j s) _ (fun i => q62 (q72.run i)) q76 (Rep.reidx q63 q72) :); have q78 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q35 _ a _ q73 q77 q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q64 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q65 q72) :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q56 (q61.run (q72.run i)) → Bool) q79 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q75
          (@Transfer.tr_std _ Type Bool))) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q64 (q72.run i) → q56 (q61.run
          (q72.run i)) → Bool) (@Transfer.Prog.models_empty q72.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q64 (q72.run i) → q56 (q61.run (q72.run i)) → Bool) q82 q81 :);
          have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q83 :); have q85 := (@Transfer.Prog.fits q72.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ =>
          Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if ρ.1.2 i then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q35
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R)
          (plus j s)) a) (HPerm q35) (fun i => ⟨⟨⟨⟨PUnit.unit, q56 (q61.run (q72.run i))⟩, q64 (q72.run i)⟩, q62 (q72.run i)⟩, q73 i⟩) q78 q84 :); (Transfer.doneBase q72.stage _ q85 :) :); (Transfer.discharge _ _ q35 _ _ q71 q86 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage (Type 1) Type) q87 :) :); (Transfer.discharge _ _ (IPred U) _ _ q60 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q90 :)
        let q100 := HEquiv q35 q35
        let q104 := flipPart s a
        let q105 := single j (column j a)
        let q106 := HEquiv.eval q105 x
        have q144 := fun (q107 : ShelfModel.Stage) => have q142 := (fun (q108 : ShelfModel.Sample → Type) (q109 : Rep q107 U q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q108
          (@Transfer.Prog.models_empty q107) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q110 (@Transfer.tr_std q107 Type Prop) :); have q112 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q141 := (fun (q113 : Reidx q107) (q114 : (i : ShelfModel.Sample) → q108 (q113.run i) → Prop) (q115 : Rep q113.stage s q114) => have q119 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ U _ (fun i => q108 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q109 q113) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q119
          (@Transfer.tr_std q113.stage Type Bool) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q120 :); have q139 := (fun (q116 : ShelfModel.Sample → Type) (q117 : Rep q113.stage R q116) =>
          have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q116 (@Transfer.Prog.models_empty q113.stage) q117 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q108
          (q113.run i) → Bool) q118 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q138 := (fun (q124 : Reidx q113.stage) (q125 : (i : ShelfModel.Sample) → q116 (q124.run i) → q108 (q113.run
          (q124.run i)) → Bool) (q126 : Rep q124.stage a q125) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q108 (q113.run (q124.run i))) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx
          (Rep.reidx q109 q113) q124) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q116 (q124.run i)) q127 (Rep.reidx q117 q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
          (IPred U) _ s _ (fun i => q114 (q124.run i)) q128 (Rep.reidx q115 q124) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q35 _ a _ q125 q129 q126 :); have q131 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ R _ (fun i => q116 (q124.run i)) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx q117 q124) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q108 (q113.run
          (q124.run i)) → Bool) q131 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q127 (@Transfer.tr_std _ Type Bool))) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q116 (q124.run i) → q108 (q113.run (q124.run i)) → Bool) (@Transfer.Prog.models_empty q124.stage) q133 :);
          have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q116 (q124.run i) → q108 (q113.run (q124.run i)) → Bool) q134 q133 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q135 :);
          have q137 := (@Transfer.Prog.fits q124.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i =>
          if ρ.1.2 i then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) s) a) (HPerm q35) (fun i => ⟨⟨⟨⟨PUnit.unit, q108 (q113.run
          (q124.run i))⟩, q116 (q124.run i)⟩, q114 (q124.run i)⟩, q125 i⟩) q130 q136 :); (Transfer.doneBase q124.stage _ q137 :) :); (Transfer.discharge _ _ q35 _ _ q123 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q113.stage (Type 1) Type) q139 :) :); (Transfer.discharge _ _ (IPred U) _ _ q112 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 (Type 1) Type) q142 :)
        have q180 := fun (q149 : ShelfModel.Stage) => have q178 := (fun (q150 : ShelfModel.Sample → Type) (q151 : Rep q149 U q150) => have q177 := (fun (q152 : Reidx q149) (q153 : (i : ShelfModel.Sample) → q150 (q152.run i))
          (q154 : Rep q152.stage j q153) => have q175 := (fun (q155 : ShelfModel.Sample → Type) (q156 : Rep q152.stage R q155) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q155
          (@Transfer.Prog.models_empty q152.stage) q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q157 (@Transfer.tr_std q152.stage Type Bool) :); have q159 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q158 :); have q174 := (fun (q160 : Reidx q152.stage) (q161 : (i : ShelfModel.Sample) → q155 (q160.run i) → Bool) (q162 : Rep q160.stage (column j a) q161) => have q163 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ U _ (fun i => q150 (q152.run (q160.run i))) (@Transfer.Prog.models_empty q160.stage) (Rep.reidx (Rep.reidx q151 q152) q160) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q155
          (q160.run i)) q163 (Rep.reidx q156 q160) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ j _ (fun i => q153 (q160.run i)) q164 (Rep.reidx q154 q160) :); have q166 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → Bool) (Packet R) _ (column j a) _ q161 q165 q162 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q155 (q160.run i)) (@Transfer.Prog.models_empty q160.stage) (Rep.reidx q156 q160) :);
          have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q150 (q152.run (q160.run i)) → Bool) q167 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q163
          (@Transfer.tr_std _ Type Bool))) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q155 (q160.run i) → q150 (q152.run
          (q160.run i)) → Bool) (@Transfer.Prog.models_empty q160.stage) q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q155 (q160.run i) → q150 (q152.run (q160.run i)) → Bool) q170 q169 :);
          have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q171 :); have q173 := (@Transfer.Prog.fits q160.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm
          (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r j => if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) j) (column j a)) (HPerm q35)
          (fun i => ⟨⟨⟨⟨PUnit.unit, q150 (q152.run (q160.run i))⟩, q155 (q160.run i)⟩, q153 (q160.run i)⟩, q161 i⟩) q166 q172 :); (Transfer.doneBase q160.stage _ q173 :) :); (Transfer.discharge _ _ (Packet R) _ _ q159 q174 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152.stage (Type 1) Type) q175 :) :); (Transfer.discharge _ _ _ _ _ q151 q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q149 (Type 1) Type) q178 :)
        have q213 := fun (q182 : ShelfModel.Stage) => have q211 := (fun (q183 : ShelfModel.Sample → Type) (q184 : Rep q182 R q183) => have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q183
          (@Transfer.Prog.models_empty q182) q184 :); have q209 := (fun (q185 : ShelfModel.Sample → Type) (q186 : Rep q182 U q185) => have q188 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q185
          (@Transfer.Prog.models_empty q182) q186 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q188 (@Transfer.tr_std q182 Type Bool) :); have q190 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q185 i → Bool) q187 q190 :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q191 :); have q208 := (fun
          (q193 : Reidx q182) (q194 : (i : ShelfModel.Sample) → q183 (q193.run i) → q185 (q193.run i) → Bool) (q195 : Rep q193.stage a q194) => have q206 := (fun (q196 : Reidx q193.stage) (q197 : (i : ShelfModel.Sample) → q185 (q193.run
          (q196.run i))) (q198 : Rep q196.stage j q197) => have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q183 (q193.run (q196.run i))) (@Transfer.Prog.models_empty q196.stage) (Rep.reidx
          (Rep.reidx q184 q193) q196) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q185 (q193.run (q196.run i))) q199 (Rep.reidx (Rep.reidx q186 q193) q196) :); have q201 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2 → Bool) q35 _ a _ (fun i => q194 (q196.run i)) q200 (@Rep.reidx _ q35 _ a q194 q195 q196) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ j _ q197 q201 q198 :);
          have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q199 (@Transfer.tr_std q196.stage Type Bool) :); have q204 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q203 :);
          have q205 := (@Transfer.Prog.fits q196.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ r => ρ.1.2 r ρ.2) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) U) a) j) (Packet R) (fun i => ⟨⟨⟨⟨PUnit.unit, q183 (q193.run (q196.run i))⟩, q185 (q193.run (q196.run i))⟩, q194
          (q196.run i)⟩, q197 i⟩) q202 q204 :); (Transfer.doneBase q196.stage _ q205 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q186 q193) q206 :) :); (Transfer.discharge _ _ q35 _ _ q192 q208 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q182 (Type 1) Type) q209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q182 (Type 1) Type) q211 :)
        let q227 := HEquiv.eval q104 x
        have q247 := fun (q1 : ShelfModel.Stage) => have q245 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q244 := (fun
          (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage s q9) => have q242 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i))) (q13 : Rep q11.stage j q12) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr U (fixed Prop)) _ s _ (fun i => q9 (q11.run i)) q15
          (Rep.reidx q10 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ j _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 U (fixed Prop) s j) _ q17 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval s j) _ (fun i => q9 (q11.run i) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q19 :); have q240 := (fun (q21 : Reidx q11.stage) (q22 : ∀ (i : ShelfModel.Sample), ¬q9 (q11.run (q21.run i)) (q12 (q21.run i))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run
          (q11.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q26
          (@Transfer.tr_std q21.stage Type Bool) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q238 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q21.stage R q23) =>
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q23 (@Transfer.Prog.models_empty q21.stage) q24 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q2 (q8.run (q11.run
          (q21.run i))) → Bool) q25 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q237 := (fun (q32 : Reidx q21.stage) (q33 : (i : ShelfModel.Sample) → q23 (q32.run i) → q2 (q8.run (q11.run
          (q21.run (q32.run i)))) → Bool) (q34 : Rep q32.stage a q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q23 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q24 q32) :);
          have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q21) q32 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run (q11.run (q21.run (q32.run i)))))
          (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q38 (@Transfer.tr_std q32.stage Type Bool) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q2 (q8.run (q11.run (q21.run (q32.run i)))) → Bool) q36 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q41 :); have q236 := (fun (q43 : Reidx q32.stage) (q44 : (i : ShelfModel.Sample) → q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool) (q45 : Rep q43.stage x q44) =>
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q23 (q32.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q24 q32) q43) :); have q48 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run (q11.run (q21.run (q32.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ U _ q37 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ Bit _ (fun i => Bool) q48 (@Transfer.tr_std q43.stage Type Bool) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _
          (fun i => q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool) q47 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _
          (fun i => q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool) (@Transfer.Prog.models_empty q43.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => q23
          (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool) q53 q52 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) U _ j _ (fun i => q12 (q21.run (q32.run (q43.run i)))) q48
          (@Rep.reidx _ U _ j _ (@Rep.reidx _ U _ j _ (@Rep.reidx _ U _ j q12 q13 q21) q32) q43) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred U) _ s _ (fun i => q9 (q11.run (q21.run (q32.run
          (q43.run i))))) q93 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx q10 q11) q21) q32) q43) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@plus._proof_1 U j s) _ q94 :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q23 (q32.run (q43.run i))) q48 (Rep.reidx (Rep.reidx q24 q32) q43) :); have q97 := (@Transfer.Prog.models_push q43.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Prop) (IPred U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) (plus j s)
          (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q11.run (q21.run (q32.run (q43.run i)))))⟩, q23 (q32.run (q43.run i))⟩) (fun i j => j = q12 (q21.run (q32.run (q43.run i))) ∨ q9 (q11.run (q21.run (q32.run (q43.run i)))) j) q96 q95 :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q35 _ a _ (fun i => q33 (q43.run i)) q97 (@Rep.reidx _ q35 _ a q33 q34 q43) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q92) _ q98 :); have q101 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q35) q35) q46 (fun i => ⟨⟨PUnit.unit, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩, q23 (q32.run (q43.run i)) → q2
          (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩) (fun (i : ShelfModel.Sample) => @Core.flip (q2 (q8.run (q11.run (q21.run (q32.run (q43.run i)))))) (q23 (q32.run (q43.run i))) (fun (r : q23 (q32.run (q43.run i))) => fun
          (x82 : q2 (q8.run (q11.run (q21.run (q32.run (q43.run i)))))) => @ite Bool (x82 = q12 (q21.run (q32.run (q43.run i))) ∨ q9 (q11.run (q21.run (q32.run (q43.run i)))) x82) (Classical.propDecidable (x82 = q12 (q21.run (q32.run
          (q43.run i))) ∨ q9 (q11.run (q21.run (q32.run (q43.run i)))) x82)) (q33 (q43.run i) r x82) false)) q54 q99 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q35 _ x _ q44 q101 q45 :);
          have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q35 q35 q46 x) _ q102 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred U) _ s _ (fun i => q9 (q11.run (q21.run (q32.run
          (q43.run i))))) q96 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx q10 q11) q21) q32) q43) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q35 _ a _ (fun i => q33
          (q43.run i)) q145 (@Rep.reidx _ q35 _ a q33 q34 q43) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q144) _ q146 :); have q148 := (@Transfer.Prog.models_push q43.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q35) q35) q104 (fun i =>
          ⟨⟨PUnit.unit, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩) (fun i => Core.flip fun r i_1 =>
          if q9 (q11.run (q21.run (q32.run (q43.run i)))) i_1 then q33 (q43.run i) r i_1 else false) q54 q147 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ j _ (fun i => q12 (q21.run (q32.run (q43.run i)))) q96
          (@Rep.reidx _ U _ j _ (@Rep.reidx _ U _ j _ (@Rep.reidx _ U _ j q12 q13 q21) q32) q43) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run (q11.run (q21.run (q32.run (q43.run i)))))) q47
          (@Rep.reidx _ q4 _ U _ q37 q43) :); have q215 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → Bool) q35 _ a _ (fun i => q33 (q43.run i)) q214 (Rep.reidx q34 q43) :); have q216 := (Rep.reidx (Rep.reidx
          (Rep.reidx q13 q21) q32) q43 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ j _ (fun i => q12 (q21.run (q32.run (q43.run i)))) q215 q216 :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q213) _ q217 :); have q219 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) j) (column j a) (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q21.run (q32.run (q43.run i)))))⟩, q23 (q32.run (q43.run i))⟩, q12 (q21.run (q32.run (q43.run i)))⟩) (fun i r => q33 (q43.run i) r (q12 (q21.run (q32.run (q43.run i))))) q181 q218 :);
          have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q180) _ q219 :); have q221 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q100 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q35) q35) q105 (fun i => ⟨⟨PUnit.unit, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run
          (q43.run i))))) → Bool⟩, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩) (fun i => Core.flip fun r j => if j = q12 (q21.run (q32.run (q43.run i))) then q33 (q43.run i) r (q12 (q21.run
          (q32.run (q43.run i)))) else false) q54 q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q35 _ x _ q44 q221 q45 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HEquiv.eval._proof_1 q35 q35 q105 x) _ q222 :); have q224 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q35 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q35) q35) q104) q106 (fun i =>
          ⟨⟨⟨PUnit.unit, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩, Core.flip fun r i_1 => if q9
          (q11.run (q21.run (q32.run (q43.run i)))) i_1 then q33 (q43.run i) r i_1 else false⟩) (fun i => DFunLike.coe (Core.flip fun r j => if j = q12 (q21.run (q32.run (q43.run i))) then q33 (q43.run i) r (q12 (q21.run (q32.run
          (q43.run i)))) else false) (q44 i)) q148 q223 :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q35 q35 q104 q106) _ q224 :); have q226 := (Transfer.tr_eq _ _ (HEquiv.eval q46 x)
          (HEquiv.eval q104 q106) _ _ q103 q225 :); have q228 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q35 q35 q104 x) _ (@Transfer.Prog.models_push _ _ _ q35 _ x _ q44 q148 q45) :);
          have q229 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q100
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q35) q35) q105) q227 (fun i => ⟨⟨⟨PUnit.unit, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run
          (q21.run (q32.run (q43.run i))))) → Bool⟩, q23 (q32.run (q43.run i)) → q2 (q8.run (q11.run (q21.run (q32.run (q43.run i))))) → Bool⟩, Core.flip fun r j => if j = q12 (q21.run (q32.run (q43.run i))) then q33 (q43.run i) r (q12
          (q21.run (q32.run (q43.run i)))) else false⟩) (fun i => DFunLike.coe (Core.flip fun r i_1 => if q9 (q11.run (q21.run (q32.run (q43.run i)))) i_1 then q33 (q43.run i) r i_1 else false) (q44 i)) q221 q228 :);
          have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q35 q35 q105 q227) _ q229 :); have q231 := (Transfer.tr_eq _ _ (HEquiv.eval q46 x) (HEquiv.eval q105 q227) _ _ q103 q230 :); have q234 := (fun
          (q232 : ShelfModel.Sample) => @q0 _ _ _ (q22 (q32.run (q43.run q232))) (q23 (q32.run (q43.run q232))) (q33 (q43.run q232)) (q44 q232) :); have q235 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q226 q231) q234 :);
          (Transfer.doneBase q43.stage _ q235 :) :); (Transfer.discharge _ _ q35 _ _ q42 q236 :) :); (Transfer.discharge _ _ q35 _ _ q31 q237 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage (Type 1) Type) q238 :) :);
          (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not (j ∈ s) _ q20) q240 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q242 :) :); (Transfer.discharge _ _ (IPred U) _ _ q7 q244 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q245 :)
        exact Transfer.doneClose _ _ q247); rename_i qc1 qc0; clear U R qc1 X lx cost_flip qc0 a s j k x; intro U s j k R a x)
    constructor <;> funext r i <;> by_cases e : i = j <;> simp [e,k]

theorem cost_mask [G.Small U] (S : HFinset U) (a : Tape U R)
    {b : G.R} (h : ∀ i, i ∈ S → ∀ p, cost X (single i p) ≤ b) :
    cost X (flipIn S a) ≤ G.res (HFinset.card S) * b := by
  rw [show flipIn S a = flip (mask S a) from HEquiv.ext (flipIn_apply S a)]
  apply (cost_flip lx _).trans
  rw [← Scale.sumOn_const, ← Scale.sum_mask (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty U) S) J) ‹Plot x›)) (fun _ => Iff.rfl) (by exact fun I => plot_fun fun J r x a => legal_auto b J)]
  (suffices q0 : ∀ (i : NSA.Obj.El U), cost X (single i (column i (mask S a))) ≤ if i ∈ S then b else 0 from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      let q5 := GermKit.U.standard Type
      let q6 := Tape U R
      have q47 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q84 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool))))
      have q89 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El U) (q3 : Plot q2) => have q4 := (Plot.app (@legal_cost G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (Plot.app q4 (@legal_auto _ _ _
        (NSA.instAllLegalEl q5) q6 q1) :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) =>
        @tape_nonempty U R :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11 (plot_proof q11) :); have q46 := (fun (q13 : NSA.Obj.El q1.obj) => have q45 := (fun (q14 : ShelfModel.Stage) => have q43 := (fun (q15 : ShelfModel.Sample → Type)
        (q16 : Rep q14 U q15) => have q42 := (fun (q17 : Reidx q14) (q18 : (i : ShelfModel.Sample) → q15 (q17.run i)) (q19 : Rep q17.stage (q2 q13) q18) => have q40 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q17.stage R q20) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ R _ q20 (@Transfer.Prog.models_empty q17.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q22
        (@Transfer.tr_std q17.stage Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q39 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → q20 (q25.run i) → Bool)
        (q27 : Rep q25.stage (column (q2 q13) (mask S a)) q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ U _ (fun i => q15 (q17.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
        (Rep.reidx q16 q17) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ R _ (fun i => q20 (q25.run i)) q28 (Rep.reidx q21 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ (q2 q13) _ (fun i =>
        q18 (q25.run i)) q29 (Rep.reidx q19 q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Packet R) _ (column (q2 q13) (mask S a)) _ q26 q30 q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ R _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Packet U) _ (fun i => q15 (q17.run (q25.run i)) → Bool) q32
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q28 (@Transfer.tr_std _ Type Bool))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => q20 (q25.run i) → q15 (q17.run (q25.run i)) → Bool) (@Transfer.Prog.models_empty q25.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ q6 _ (fun i => q20 (q25.run i) → q15 (q17.run (q25.run i)) → Bool) q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q36 :); have q38 := (@Transfer.Prog.fits q25.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r j => if j = ρ.1.2 then ρ.2 r else false) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) R) (q2 q13)) (column (q2 q13) (mask S a))) (HPerm q6) (fun i => ⟨⟨⟨⟨PUnit.unit, q15 (q17.run (q25.run i))⟩, q20 (q25.run i)⟩, q18
        (q25.run i)⟩, q26 i⟩) q31 q37 :); (Transfer.doneBase q25.stage _ q38 :) :); (Transfer.discharge _ _ (Packet R) _ _ q24 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q40 :) :);
        (Transfer.discharge _ _ _ _ _ q16 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 1) Type) q43 :) :); (Transfer.doneClose _ _ q45 :) :); have q48 := (@legal_auto _ _ _ q47 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) R) q1 :); have q49 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q48 q3 :); have q83 := (fun
        (q50 : NSA.Obj.El q1.obj) => have q82 := (fun (q51 : ShelfModel.Stage) => have q80 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q51 R q52) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ R _ q52
        (@Transfer.Prog.models_empty q51) q53 :); have q78 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q51 U q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ U _ q54 (@Transfer.Prog.models_empty q51) q55 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q57 (@Transfer.tr_std q51 Type Bool) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Packet U) _ (fun i => q54 i → Bool) q56 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q77 := (fun (q62 : Reidx q51)
        (q63 : (i : ShelfModel.Sample) → q52 (q62.run i) → q54 (q62.run i) → Bool) (q64 : Rep q62.stage (mask S a) q63) => have q75 := (fun (q65 : Reidx q62.stage) (q66 : (i : ShelfModel.Sample) → q54 (q62.run (q65.run i)))
        (q67 : Rep q65.stage (q2 q50) q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ R _ (fun i => q52 (q62.run (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q53 q62) q65) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ U _ (fun i => q54 (q62.run (q65.run i))) q68 (Rep.reidx (Rep.reidx q55 q62) q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → Bool) q6 _
        (mask S a) _ (fun i => q63 (q65.run i)) q69 (@Rep.reidx _ q6 _ _ q63 q64 q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ (q2 q50) _ q66 q70 q67 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Bit _ (fun i => Bool) q68 (@Transfer.tr_std q65.stage Type Bool) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (@Transfer.Prog.fits q65.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ r => ρ.1.2 r ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) (fun ρ =>
        ρ.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q5 Transfer.Prog.empty R) U) (mask S a)) (q2 q50)) (Packet R) (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q62.run (q65.run i))⟩, q54 (q62.run (q65.run i))⟩, q63 (q65.run i)⟩, q66 i⟩) q71 q73 :); (Transfer.doneBase q65.stage _ q74 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q55 q62) q75 :) :); (Transfer.discharge _ _ q6 _ _ q61 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q51 (Type 1) Type) q80 :) :); (Transfer.doneClose _ _ q82 :) :); have q85 := (@legal_auto _ _ _ q84 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) q6 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty R) U) (mask S a)) q1 :); have q86 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q85 q3 :);
        have q87 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Bool) _ _ (fun i => column (q2 i) (mask S a)) q49 (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q86) :);
        (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 (lx q1)) (fun i => single (q2 i) (column (q2 i) (mask S a))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q87) :)
      have q90 := @tape_nonempty U R
      have q91 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => cost X (single i (column i
        (mask S a)))) q89
      have q92 := @Scale.small_hFinite _ _ qi2
      have q93 := @testable_sub _ (HFinset.pred (HFinset.univ U)) (@Scale.Small.testable _ _ qi2)
      have q94 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q93
      have q95 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi2)
      have q96 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ U))) (fun i => cost X (single i (column i (mask S a)))) q91
      have q100 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
      have q105 := fun (q97 : Probe) (q98 : NSA.Obj.El q97.obj → NSA.Obj.El U) (q99 : Plot q98) => have q101 := (@legal_auto _ _ _ q100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) S) q97 :); have q102 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q101 q99 :); have q103 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) q102 :);
        (plot_ite q103 (@legal_auto _ _ _ (Scale.instAllLegalR G) b q97) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q97) :)
      have q106 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        if i ∈ S then b else 0) q105
      have q107 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ U))) (fun i => if i ∈ S then b else 0) q106
      have q108 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q94 q95 _ (@instSupportCount U (HFinset.univ U))
      have q109 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q96 q107 True.intro q0)); intro i
  split
  · next m => exact h i m _
  · next m =>
      rw [show single i (column i (mask S a)) = 1 from ?_, cost_one]
      apply HEquiv.ext; intro; (suffices q0 : ∀ {U : Type} (S : Finset U), ∀ i ∉ S, ∀ {R : Type} (a x : R → U → Bool), Eq (α := R → U → Bool) (DFunLike.coe (F := (R → U → Bool) ≃ (R → U → Bool)) (β := fun (x : R → U → Bool) => R → U → Bool)
                                  (Core.flip fun (r : R) (j : U) => if j = i then (fun (r : R) => ((fun (r : R) (i : U) => if i ∈ S then a r i else false) r i : Bool)) r else false) x : R → U → Bool) (DFunLike.coe
                                  (F := (R → U → Bool) ≃ (R → U → Bool)) (β := fun (x : R → U → Bool) => R → U → Bool) (Equiv.refl (R → U → Bool)) x : R → U → Bool) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q4 := GermKit.U.standard Type
                                   let q28 := Tape U R
                                   let q39 := column i (mask S a)
                                   let q40 := single i q39
                                   have q80 := fun (q49 : ShelfModel.Stage) => have q78 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 U q50) => have q77 := (fun (q52 : Reidx q49) (q53 : (i : ShelfModel.Sample) → q50 (q52.run i))
                                     (q54 : Rep q52.stage i q53) => have q75 := (fun (q55 : ShelfModel.Sample → Type) (q56 : Rep q52.stage R q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q55
                                     (@Transfer.Prog.models_empty q52.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q57 (@Transfer.tr_std q52.stage Type Bool) :);
                                     have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q74 := (fun (q60 : Reidx q52.stage) (q61 : (i : ShelfModel.Sample) → q55 (q60.run i) → Bool)
                                     (q62 : Rep q60.stage q39 q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q50 (q52.run (q60.run i))) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx
                                     (Rep.reidx q51 q52) q60) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q55 (q60.run i)) q63 (Rep.reidx q56 q60) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ρ.1.2) U _ i _ (fun i => q53 (q60.run i)) q64 (Rep.reidx q54 q60) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Packet R) _ q39 _ q61 q65 q62 :);
                                     have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q55 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q56 q60) :); have q68 := (Transfer.Prog.models_push _
                                     (fun ρ => Type) q4 _ (Packet U) _ (fun i => q50 (q52.run (q60.run i)) → Bool) q67 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q63
                                     (@Transfer.tr_std _ Type Bool))) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q55
                                     (q60.run i) → q50 (q52.run (q60.run i)) → Bool) (@Transfer.Prog.models_empty q60.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q55 (q60.run i) → q50
                                     (q52.run (q60.run i)) → Bool) q70 q69 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q60.stage
                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × (ρ.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r j => if j = ρ.1.2 then ρ.2 r else false)
                                     (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push
                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) i) q39) (HPerm q28) (fun i => ⟨⟨⟨⟨PUnit.unit, q50 (q52.run (q60.run i))⟩, q55
                                     (q60.run i)⟩, q53 (q60.run i)⟩, q61 i⟩) q66 q72 :); (Transfer.doneBase q60.stage _ q73 :) :); (Transfer.discharge _ _ (Packet R) _ _ q59 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q52.stage (Type 1) Type) q75 :) :); (Transfer.discharge _ _ _ _ _ q51 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q78 :)
                                   have q115 := fun (q84 : ShelfModel.Stage) => have q113 := (fun (q85 : ShelfModel.Sample → Type) (q86 : Rep q84 R q85) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q85
                                     (@Transfer.Prog.models_empty q84) q86 :); have q111 := (fun (q87 : ShelfModel.Sample → Type) (q88 : Rep q84 U q87) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q87
                                     (@Transfer.Prog.models_empty q84) q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q90 (@Transfer.tr_std q84 Type Bool) :);
                                     have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q87 i → Bool) q89 q92 :);
                                     have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q110 := (fun (q95 : Reidx q84) (q96 : (i : ShelfModel.Sample) → q85 (q95.run i) → q87 (q95.run i) → Bool)
                                     (q97 : Rep q95.stage (mask S a) q96) => have q108 := (fun (q98 : Reidx q95.stage) (q99 : (i : ShelfModel.Sample) → q87 (q95.run (q98.run i))) (q100 : Rep q98.stage i q99) =>
                                     have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q85 (q95.run (q98.run i))) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx (Rep.reidx q86 q95) q98) :);
                                     have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q87 (q95.run (q98.run i))) q101 (Rep.reidx (Rep.reidx q88 q95) q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ρ.1.2 → ρ.2 → Bool) q28 _ (mask S a) _ (fun i => q96 (q98.run i)) q102 (@Rep.reidx _ q28 _ _ q96 q97 q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ q99 q103 q100 :);
                                     have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q101 (@Transfer.tr_std q98.stage Type Bool) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                     ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (@Transfer.Prog.fits q98.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Bool) (fun ρ r => ρ.1.2 r ρ.2)
                                     (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → Bool)) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) q28
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) U) (mask S a)) i) (Packet R) (fun i => ⟨⟨⟨⟨PUnit.unit, q85 (q95.run
                                     (q98.run i))⟩, q87 (q95.run (q98.run i))⟩, q96 (q98.run i)⟩, q99 i⟩) q104 q106 :); (Transfer.doneBase q98.stage _ q107 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q88 q95) q108 :) :);
                                     (Transfer.discharge _ _ q28 _ _ q94 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 (Type 1) Type) q111 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 (Type 1) Type) q113 :)
                                   have q147 := fun (q116 : ShelfModel.Stage) => have q145 := (fun (q117 : ShelfModel.Sample → Type) (q118 : Rep q116 U q117) => have q143 := (fun (q119 : Reidx q116) (q120 : (i : ShelfModel.Sample) → Finset
                                     (q117 (q119.run i))) (q121 : Rep q119.stage S q120) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q117 (q119.run i)) (@Transfer.Prog.models_empty q119.stage)
                                     (Rep.reidx q118 q119) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q125 (@Transfer.tr_std q119.stage Type Bool) :); have q127 := (Transfer.Prog.rep_readType _
                                     (fun ρ => ρ.1.2 → ρ.2) _ _ q126 :); have q141 := (fun (q122 : ShelfModel.Sample → Type) (q123 : Rep q119.stage R q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q122
                                     (@Transfer.Prog.models_empty q119.stage) q123 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q117 (q119.run i) → Bool) q124 q127 :);
                                     have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q128 :); have q140 := (fun (q130 : Reidx q119.stage) (q131 : (i : ShelfModel.Sample) → q122 (q130.run i) → q117 (q119.run
                                     (q130.run i)) → Bool) (q132 : Rep q130.stage a q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q122 (q130.run i)) (@Transfer.Prog.models_empty q130.stage)
                                     (Rep.reidx q123 q130) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q117 (q119.run (q130.run i))) q133 (Rep.reidx (Rep.reidx q118 q119) q130) :);
                                     have q135 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ S _ (fun i => q120 (q130.run i)) q134 (Rep.reidx q121 q130) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
                                     ρ.1.1.2 → ρ.1.2 → Bool) q28 _ a _ q131 q135 q132 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q117 (q119.run (q130.run i)) → Bool) q133
                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q130.stage) (Rep.reidx
                                     (Rep.reidx q118 q119) q130)) (@Transfer.tr_std _ Type Bool))) :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q137 :); have q139 := (@Transfer.Prog.fits q130.stage
                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) × (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) (fun ρ r i => if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push
                                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q28 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.2) (HFinset U)
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) U) S) a) q28 (fun i => ⟨⟨⟨⟨PUnit.unit, q122 (q130.run i)⟩, q117
                                     (q119.run (q130.run i))⟩, q120 (q130.run i)⟩, q131 i⟩) q136 q138 :); (Transfer.doneBase q130.stage _ q139 :) :); (Transfer.discharge _ _ q28 _ _ q129 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q119.stage (Type 1) Type) q141 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q116 _ _ _ _ (@Transfer.Prog.models_push q116 (PUnit.{1}) _ q4 _ U _ q117
                                     (@Transfer.Prog.models_empty q116) q118)) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 1) Type) q145 :)
                                   have q182 := fun (q1 : ShelfModel.Stage) => have q180 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q178 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i)))
                                     (q7 : Rep q5.stage S q6) => have q176 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type) q4 _ U _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                     (HFinset U) _ S _ (fun i => q6 (q8.run i)) q11 (Rep.reidx q7 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     ρ.2 ∈ ρ.1.2) _ _ q13 :); have q174 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), q9 (q15.run i) ∉ q6 (q8.run (q15.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type) q4 _ U _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type) q4 _ Bit _ (fun i => Bool) q20 (@Transfer.tr_std q15.stage Type Bool) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q172 := (fun
                                     (q17 : ShelfModel.Sample → Type) (q18 : Rep q15.stage R q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :);
                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q5.run (q8.run (q15.run i))) → Bool) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                     ρ.1.2 → ρ.2) _ _ q23 :); have q171 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → q17 (q25.run i) → q2 (q5.run (q8.run (q15.run (q25.run i)))) → Bool) (q27 : Rep q25.stage a q26) =>
                                     have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q17 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q18 q25) :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx
                                     (Rep.reidx q3 q5) q8) q15) q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q30 :);
                                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q25.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                     ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run i)))) → Bool) q29 q33 :);
                                     have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q170 := (fun (q36 : Reidx q25.stage) (q37 : (i : ShelfModel.Sample) → q17 (q25.run (q36.run i)) → q2 (q5.run (q8.run
                                     (q15.run (q25.run (q36.run i))))) → Bool) (q38 : Rep q36.stage qi1 q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q17 (q25.run (q36.run i)))
                                     (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q18 q25) q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run
                                     (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ U _ q30 q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q42
                                     (@Transfer.tr_std q36.stage Type Bool) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _
                                     (fun i => q2 (q5.run (q8.run (q15.run (q25.run (q36.run i))))) → Bool) q41 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _
                                     (fun ρ => Type) q4 _ q28 _ (fun i => q17 (q25.run (q36.run i)) → q2 (q5.run (q8.run (q15.run (q25.run (q36.run i))))) → Bool) (@Transfer.Prog.models_empty q36.stage) q46 :);
                                     have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q17 (q25.run (q36.run i)) → q2 (q5.run (q8.run (q15.run (q25.run (q36.run i))))) → Bool) q47 q46 :);
                                     have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q17 (q25.run (q36.run i))) q42 (Rep.reidx (Rep.reidx q18 q25) q36) :); have q82 := (Rep.reidx (Rep.reidx
                                     (Rep.reidx q10 q15) q25) q36 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ i _ (fun i => q9 (q15.run (q25.run (q36.run i)))) q81 q82 :); have q148 := (Transfer.Prog.models_push _
                                     (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q8.run (q15.run (q25.run (q36.run i)))))) q41 (@Rep.reidx _ q4 _ U _ q30 q36) :); have q149 := (Rep.reidx (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _
                                     (Rep.reidx q7 q8) q15) q25) q36 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ S _ (fun i => q6 (q8.run (q15.run (q25.run (q36.run i))))) q148 q149 :);
                                     have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 → Bool) q28 _ a _ (fun i => q26 (q36.run i)) q150 (@Rep.reidx _ q28 _ a q26 q27 q36) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q147) _ q151 :); have q153 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Bool) q28 (Transfer.Prog.push
                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) U) (mask S a) (fun i => ⟨⟨PUnit.unit, q17 (q25.run (q36.run i))⟩, q2 (q5.run (q8.run
                                     (q15.run (q25.run (q36.run i)))))⟩) (fun i r i_1 => if i_1 ∈ q6 (q8.run (q15.run (q25.run (q36.run i)))) then q26 (q36.run i) r i_1 else false) q148 q152 :); have q154 := (Transfer.Prog.models_push _
                                     (fun ρ => ρ.1.2) U _ i _ (fun i => q9 (q15.run (q25.run (q36.run i)))) q153 q82 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q115) _ q154 :);
                                     have q156 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2 → Bool) (Packet R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                     (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) i) q39 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run
                                     (q8.run (q15.run (q25.run (q36.run i)))))⟩, q17 (q25.run (q36.run i))⟩, q9 (q15.run (q25.run (q36.run i)))⟩) (fun i r => if q9 (q15.run (q25.run (q36.run i))) ∈ q6 (q8.run (q15.run (q25.run
                                     (q36.run i)))) then q26 (q36.run i) r (q9 (q15.run (q25.run (q36.run i)))) else false) q83 q155 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ q156 :);
                                     have q158 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q28 q28) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q28) q28) q40 (fun i => ⟨⟨PUnit.unit, q17 (q25.run (q36.run i)) → q2 (q5.run (q8.run (q15.run (q25.run (q36.run i))))) → Bool⟩, q17
                                     (q25.run (q36.run i)) → q2 (q5.run (q8.run (q15.run (q25.run (q36.run i))))) → Bool⟩) (fun i => Core.flip fun r j => if j = q9 (q15.run (q25.run (q36.run i))) then if q9 (q15.run (q25.run
                                     (q36.run i))) ∈ q6 (q8.run (q15.run (q25.run (q36.run i)))) then q26 (q36.run i) r (q9 (q15.run (q25.run (q36.run i)))) else false else false) q48 q157 :); have q159 := (Transfer.Prog.models_push _
                                     (fun ρ => ρ.1.1.2) q28 _ qi1 _ q37 q158 q38 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q28 q28 q40 qi1) _ q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instOneElHPerm._proof_1 q28) _ q47 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q28 q28) _ 1 _ (fun i => Equiv.refl (q17 (q25.run (q36.run i)) → q2 (q5.run (q8.run
                                     (q15.run (q25.run (q36.run i))))) → Bool)) q48 q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q28 _ qi1 _ q37 q162 q38 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@HEquiv.eval._proof_1 q28 q28 1 qi1) _ q163 :); have q165 := (Transfer.tr_eq _ _ (HEquiv.eval q40 qi1) (HEquiv.eval 1 qi1) _ _ q160 q164 :); have q168 := (fun (q166 : ShelfModel.Sample) => @q0 _ _ _
                                     (q16 (q25.run (q36.run q166))) (q17 (q25.run (q36.run q166))) (q26 (q36.run q166)) (q37 q166) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q165 q168) :) :);
                                     (Transfer.discharge _ _ q28 _ _ q35 q170 :) :); (Transfer.discharge _ _ q28 _ _ q24 q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q172 :) :);
                                     (Transfer.dischargeProof _ _ _ m _ (Transfer.tr_not _ _ q14) q174 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q176 :) :); (Transfer.discharge _ _ (HFinset U) _ _
                                     (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) q178 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q180 :)
                                   exact Transfer.doneClose _ _ q182); rename_i qc2 qc1 qc0; clear U R qc2 X lx cost_mask qc1 S a h i m qc0; intro U S i m R a _); funext; simp [m]

theorem cost_all (S : HFinset U)
    (h : ∀ i, i ∈ S) :
    variance X = ravg (fun a => cost X (flipIn S a)) := by
  unfold cost variance
  rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (legal_e J_1) (legal_auto V J_1)) (Plot.app (lx J_1) ‹Plot x_1›)) (Plot.app (lx J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Tape U R)) (Tape U R)) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
    (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty U) R) S) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) ‹Plot x_1›)))) (fun a x => e (X x) (X (flipIn S a x)))]
  (suffices q0 : ∀ (i : NSA.Obj.El (Tape U R)), (ravg fun i' => Flag.d (X i) (X i') ^ 2) = ravg fun i_1 => e (X i) (X (HEquiv.eval (flipIn S i_1) i)) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Tape U R
      let q5 : (Space.{1}) := internalSpace Dyn
      let q6 := GermKit.U.standard Type
      let q26 := Space.witness q5
      have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q7 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q6) q3 q1) :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun
        (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11
        (plot_proof q11) :); have q14 := (fun (q13 : NSA.Obj.El q1.obj) => @tape_nonempty U R :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 q14 (plot_proof q14) :); have q25 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q1.obj))
        (q18 : NSA.Obj.El q16.obj → NSA.Obj.El q3) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q16 :); have q21 := (Plot.app (@legal_ieval_const q16.obj q1.obj q17 q16) (plot_id q16) :);
        have q22 := (Plot.app (lx q16) (Plot.app (Plot.asLegal q4 q16) q21) :); have q23 := (Plot.app (Plot.app (@Flag.legal_d G κ C q16) q20) q22 :); (Plot.app (@Scale.legal_pow G 2 q16) (Plot.app q23 (Plot.app (lx q16) q19)) :) :);
        have q27 := (@plot_fun q1 (fun i => NSA.Obj.El q3) (fun i x => Scale.R G) q5 q26 (fun i => instLawElInternalSpaceDyn q3) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (X (q2 i)) (X i') ^ 2 :) q25 :);
        (Plot.app q15 q27 :)
      have q29 := @instHFiniteOfTestable _ qi1
      have q30 := @tape_nonempty U R
      have q31 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q26 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (X i) (X i') ^ 2 :) q28
      let q32 := HDist.measure (HDist.unif q3)
      have q33 := @HMeasure.slim_of_testable _ q32 qi1
      have q34 := @instModMassMeasure q3 G (HDist.unif q3)
      have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q32) (fun i => ravg fun i' => Flag.d (X i) (X i') ^ 2 :) q31
      have q59 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q99 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2)))
      have q108 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El q3) (q38 : Plot q37) => have q39 := (Plot.app (@legal_ravg.{0} G q36) (@legal_auto _ _ _ (NSA.instAllLegalEl q6) q3 q36) :); have q41 := (plot_proof (fun
        (q40 : NSA.Obj.El q36.obj) => qi1) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ q39 (fun (q40 : NSA.Obj.El q36.obj) => qi1) q41 :); have q44 := (plot_proof (fun (q43 : NSA.Obj.El q36.obj) => q29) :);
        have q45 := (@Plot.app _ _ _ _ _ _ _ _ q42 (fun (q43 : NSA.Obj.El q36.obj) => q29) q44 :); have q47 := (plot_proof (fun (q46 : NSA.Obj.El q36.obj) => q30) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun
        (q46 : NSA.Obj.El q36.obj) => q30) q47 :); have q106 := (fun (q49 : Probe) (q50 : NSA.Obj.El (Arr q49.obj q36.obj)) (q51 : NSA.Obj.El q49.obj → NSA.Obj.El q3) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q49 :); have q54 := (Plot.app (@legal_ieval_const q49.obj q36.obj q50 q49) (plot_id q49) :); have q55 := (Plot.app (lx q49) (Plot.app (Plot.asLegal q38 q49) q54) :); have q58 := (fun
        (q56 : NSA.Obj.El q49.obj) => @HEquiv.eval._proof_1 q3 q3 (flipIn S (q51 q56)) (q37 (ieval q50 q56)) :); have q60 := (@legal_auto _ _ _ q59 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q3) q3) q49 :); have q98 := (fun (q61 : NSA.Obj.El q49.obj) => have q97 := (fun (q62 : ShelfModel.Stage) => have q95 := (fun (q63 : ShelfModel.Sample → Type)
        (q64 : Rep q62 U q63) => have q93 := (fun (q65 : Reidx q62) (q66 : (i : ShelfModel.Sample) → Finset (q63 (q65.run i))) (q67 : Rep q65.stage S q66) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ U _ (fun i => q63
        (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q64 q65) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q71 (@Transfer.tr_std q65.stage Type Bool) :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q91 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q65.stage R q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ R _ q68
        (@Transfer.Prog.models_empty q65.stage) q69 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet U) _ (fun i => q63 (q65.run i) → Bool) q70 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q74 :); have q90 := (fun (q76 : Reidx q65.stage) (q77 : (i : ShelfModel.Sample) → q68 (q76.run i) → q63 (q65.run (q76.run i)) → Bool) (q78 : Rep q76.stage (q51 q61) q77) => have q79 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ U _ (fun i => q63 (q65.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q64 q65) q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ R _ (fun i => q68
        (q76.run i)) q79 (Rep.reidx q69 q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q66 (q76.run i)) q80 (Rep.reidx q67 q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.1.1.2 → Bool) q3 _ (q51 q61) _ q77 q81 q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ R _ (fun i => q68 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q69 q76) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet U) _ (fun i => q63 (q65.run (q76.run i)) → Bool) q83 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q79
        (@Transfer.tr_std _ Type Bool))) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q3 _ (fun i => q68 (q76.run i) → q63 (q65.run
        (q76.run i)) → Bool) (@Transfer.Prog.models_empty q76.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q3 _ (fun i => q68 (q76.run i) → q63 (q65.run (q76.run i)) → Bool) q86 q85 :);
        have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q87 :); have q89 := (@Transfer.Prog.fits q76.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm
        (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q3
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty U) R) S) (q51 q61)) (HPerm q3) (fun i => ⟨⟨⟨⟨PUnit.unit, q63 (q65.run (q76.run i))⟩, q68 (q76.run i)⟩, q66 (q76.run i)⟩, q77 i⟩) q82 q88 :); (Transfer.doneBase q76.stage _ q89 :) :);
        (Transfer.discharge _ _ q3 _ _ q75 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage (Type 1) Type) q91 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q62 _ _ _ _
        (@Transfer.Prog.models_push q62 (PUnit.{1}) _ q6 _ U _ q63 (@Transfer.Prog.models_empty q62) q64)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q95 :) :); (Transfer.doneClose _ _ q97 :) :);
        have q100 := (@legal_auto _ _ _ q99 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty U) R) S) q49 :); have q101 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q100 q52 :); have q102 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ (fun i => flipIn S (q51 i)) q60 (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q101) :); have q103 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q102 (Plot.app (Plot.asLegal q38 q49) q54) :);
        have q104 := (@Plot.app _ _ _ _ _ _ _ _ (lx q49) (fun i => HEquiv.eval (flipIn S (q51 i)) (q37 (ieval q50 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q103) :); (Plot.app (Plot.app (Plot.app
        (@legal_e G κ C q49) q53) q55) q104 :) :); have q107 := (@plot_fun q36 (fun i => NSA.Obj.El q3) (fun i x => Scale.R G) q5 q26 (fun i => instLawElInternalSpaceDyn q3) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 =>
        e (X (q37 i)) (X (HEquiv.eval (flipIn S i_1) (q37 i)))) q106 :); (Plot.app q48 q107 :)
      have q109 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q26 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => e (X i) (X (HEquiv.eval (flipIn S i_1) i))) q108
      have q110 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q32) (fun i => ravg fun i_1 => e (X i) (X (HEquiv.eval (flipIn S i_1) i))) q109
      have q111 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp q3 q32)
      have q112 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q35 q110 True.intro q0)); intro x
  rw [← ravg_equiv (hf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (legal_auto (X x) J)) (Plot.app (lx J) ‹Plot x_1›))) (flip x) _]
  (suffices q0 : ∀ (i : NSA.Obj.El (Tape U R)), Flag.d (X x) (X (HEquiv.eval (flip x) i)) ^ 2 = e (X x) (X (HEquiv.eval (flipIn S i) x)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q3 := Tape U R
      have q9 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q10 := GermKit.U.standard Type
      let q11 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q3) q3
      have q16 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Flag.legal_d G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
        (@Flag.instAllLegal G κ C V) (X x) q1 :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 q3 q3 (flip x) (q2 q7) :); have q12 := (@legal_auto _ _ _ q9 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q3 q3) q11 (flip x)) q1 :); have q13 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q12 q4 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i => HEquiv.eval (flip x) (q2 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q13) :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app (Plot.app q5 q6) q14) :)
      have q17 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (X x) (X
        (HEquiv.eval (flip x) i)) ^ 2 :) q16
      have q18 := @instHFiniteOfTestable _ qi1
      have q19 := @tape_nonempty U R
      let q20 := HDist.measure (HDist.unif q3)
      have q21 := @HMeasure.slim_of_testable _ q20 qi1
      have q22 := @instModMassMeasure q3 G (HDist.unif q3)
      have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q20) (fun i => Flag.d (X x) (X (HEquiv.eval (flip x) i)) ^ 2 :) q17
      have q32 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q71 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2)))
      have q78 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El q3) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q28 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (X x) q24 :);
        have q31 := (fun (q29 : NSA.Obj.El q24.obj) => @HEquiv.eval._proof_1 q3 q3 (flipIn S (q25 q29)) x :); have q70 := (fun (q33 : NSA.Obj.El q24.obj) => have q69 := (fun (q34 : ShelfModel.Stage) => have q67 := (fun
        (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 U q35) => have q65 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → Finset (q35 (q37.run i))) (q39 : Rep q37.stage S q38) => have q43 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ U _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Bit _ (fun i => Bool) q43
        (@Transfer.tr_std q37.stage Type Bool) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q63 := (fun (q40 : ShelfModel.Sample → Type) (q41 : Rep q37.stage R q40) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ R _ q40 (@Transfer.Prog.models_empty q37.stage) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Packet U) _ (fun i => q35
        (q37.run i) → Bool) q42 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q62 := (fun (q48 : Reidx q37.stage) (q49 : (i : ShelfModel.Sample) → q40 (q48.run i) → q35 (q37.run
        (q48.run i)) → Bool) (q50 : Rep q48.stage (q25 q33) q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ U _ (fun i => q35 (q37.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx
        (Rep.reidx q36 q37) q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ R _ (fun i => q40 (q48.run i)) q51 (Rep.reidx q41 q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2)
        (HFinset U) _ S _ (fun i => q38 (q48.run i)) q52 (Rep.reidx q39 q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q3 _ (q25 q33) _ q49 q53 q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ R _ (fun i => q40 (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q41 q48) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Packet U) _ (fun i => q35 (q37.run (q48.run i)) → Bool) q55
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ q51 (@Transfer.tr_std _ Type Bool))) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q3 _ (fun i => q40 (q48.run i) → q35 (q37.run (q48.run i)) → Bool) (@Transfer.Prog.models_empty q48.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ q3 _ (fun i => q40 (q48.run i) → q35 (q37.run (q48.run i)) → Bool) q58 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q59 :); have q61 := (@Transfer.Prog.fits q48.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i => if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q3 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty U) R) S) (q25 q33)) (HPerm q3) (fun i => ⟨⟨⟨⟨PUnit.unit, q35 (q37.run (q48.run i))⟩, q40 (q48.run i)⟩, q38
        (q48.run i)⟩, q49 i⟩) q54 q60 :); (Transfer.doneBase q48.stage _ q61 :) :); (Transfer.discharge _ _ q3 _ _ q47 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37.stage (Type 1) Type) q63 :) :);
        (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q10 _ U _ q35 (@Transfer.Prog.models_empty q34) q36)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q34 (Type 1) Type) q67 :) :); (Transfer.doneClose _ _ q69 :) :); have q72 := (@legal_auto _ _ _ q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty U) R) S) q24 :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q72 q26 :);
        have q74 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => flipIn S (q25 i)) (@legal_auto _ _ _ q32 q11 q24) (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q73) :); have q75 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.1.2) q74 (@legal_auto _ _ _ (NSA.instAllLegalEl q3) x q24) :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ (lx q24) (fun i => HEquiv.eval (flipIn S (q25 i)) x) (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q75) :);
        (Plot.app (Plot.app (Plot.app (@legal_e G κ C q24) q27) q28) q76 :)
      have q79 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X x) (X (HEquiv.eval
        (flipIn S i) x))) q78
      have q80 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q20) (fun i => e (X x) (X (HEquiv.eval (flipIn S i) x))) q79
      have q81 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q21 q22 _ (@instSupportSupp q3 q20)
      have q82 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q23 q80 True.intro q0)); intro a
  rw [show flipIn S a x = flip x a from by (suffices q0 : ∀ {x14 : Type}, ∀ (x15 : Finset x14), (∀ (i : x14), i ∈ x15) → ∀ {x17 : Type}, ∀ (x18 : x17 → x14 → Bool), ∀ (x19 : x17 → x14 → Bool), @Eq (x17 → x14 → Bool) (@DFunLike.coe
                                              ((x17 → x14 → Bool) ≃ (x17 → x14 → Bool)) (x17 → x14 → Bool) (fun x => x17 → x14 → Bool) _ (Core.flip fun r i => if i ∈ x15 then x18 r i else false) x19) (@DFunLike.coe
                                              ((x17 → x14 → Bool) ≃ (x17 → x14 → Bool)) (x17 → x14 → Bool) (fun x => x17 → x14 → Bool) _ (Core.flip x19) x18) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q4 := GermKit.U.standard Type
                                               let q31 := Tape U R
                                               have q85 := fun (q50 : ShelfModel.Stage) => have q83 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q50 U q51) => have q81 := (fun (q53 : Reidx q50) (q54 : (i : ShelfModel.Sample) → Finset
                                                 (q51 (q53.run i))) (q55 : Rep q53.stage S q54) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q51 (q53.run i)) (@Transfer.Prog.models_empty q53.stage)
                                                 (Rep.reidx q52 q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q59 (@Transfer.tr_std q53.stage Type Bool) :);
                                                 have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q79 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q53.stage R q56) =>
                                                 have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q56 (@Transfer.Prog.models_empty q53.stage) q57 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                                 (Packet U) _ (fun i => q51 (q53.run i) → Bool) q58 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q78 := (fun (q64 : Reidx q53.stage)
                                                 (q65 : (i : ShelfModel.Sample) → q56 (q64.run i) → q51 (q53.run (q64.run i)) → Bool) (q66 : Rep q64.stage a q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i =>
                                                 q51 (q53.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q52 q53) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q56
                                                 (q64.run i)) q67 (Rep.reidx q57 q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q54 (q64.run i)) q68 (Rep.reidx q55 q64) :);
                                                 have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q31 _ a _ q65 q69 q66 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q56
                                                 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q57 q64) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q51 (q53.run
                                                 (q64.run i)) → Bool) q71 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q67 (@Transfer.tr_std _ Type Bool))) :); have q73 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q56 (q64.run i) → q51 (q53.run (q64.run i)) → Bool)
                                                 (@Transfer.Prog.models_empty q64.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q56 (q64.run i) → q51 (q53.run (q64.run i)) → Bool) q74 q73 :);
                                                 have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q75 :); have q77 := (@Transfer.Prog.fits q64.stage
                                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) × (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.Perm (ρ.1.1.2 → ρ.1.1.1.2 → Bool)) (fun ρ => Core.flip fun r i =>
                                                 if i ∈ ρ.1.2 then ρ.2 r i else false) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Finset ρ.1.2) (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q31 (Transfer.Prog.push
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Finset ρ.1.2) (HFinset U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Type) q4 Transfer.Prog.empty U) R) S) a) (HPerm q31) (fun i => ⟨⟨⟨⟨PUnit.unit, q51 (q53.run (q64.run i))⟩, q56 (q64.run i)⟩, q54 (q64.run i)⟩, q65 i⟩) q70 q76 :);
                                                 (Transfer.doneBase q64.stage _ q77 :) :); (Transfer.discharge _ _ q31 _ _ q63 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage (Type 1) Type) q79 :) :);
                                                 (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q50 _ _ _ _ (@Transfer.Prog.models_push q50 (PUnit.{1}) _ q4 _ U _ q51 (@Transfer.Prog.models_empty q50) q52)) q81 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q83 :)
                                               have q122 := fun (q93 : ShelfModel.Stage) => have q120 := (fun (q94 : ShelfModel.Sample → Type) (q95 : Rep q93 R q94) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q94
                                                 (@Transfer.Prog.models_empty q93) q95 :); have q118 := (fun (q96 : ShelfModel.Sample → Type) (q97 : Rep q93 U q96) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q96
                                                 (@Transfer.Prog.models_empty q93) q97 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q99 (@Transfer.tr_std q93 Type Bool) :);
                                                 have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q96 i → Bool) q98 q101 :);
                                                 have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q117 := (fun (q104 : Reidx q93) (q105 : (i : ShelfModel.Sample) → q94 (q104.run i) → q96
                                                 (q104.run i) → Bool) (q106 : Rep q104.stage x q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q96 (q104.run i)) (@Transfer.Prog.models_empty q104.stage)
                                                 (Rep.reidx q97 q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q94 (q104.run i)) q107 (Rep.reidx q95 q104) :); have q109 := (Transfer.Prog.models_push _
                                                 (fun ρ => ρ.2 → ρ.1.2 → Bool) q31 _ x _ q105 q108 q106 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q94 (q104.run i))
                                                 (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q95 q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q96 (q104.run i) → Bool) q110
                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q107 (@Transfer.tr_std _ Type Bool))) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 → ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q94 (q104.run i) → q96 (q104.run i) → Bool)
                                                 (@Transfer.Prog.models_empty q104.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q94 (q104.run i) → q96 (q104.run i) → Bool) q113 q112 :);
                                                 have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q114 :); have q116 := (@Transfer.Prog.fits q104.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → ρ.1.2 → Bool))
                                                 (fun ρ => Equiv.Perm (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Core.flip ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → ρ.1.2 → Bool) q31 (Transfer.Prog.push
                                                 ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) R) x) (HPerm q31) (fun i => ⟨⟨⟨PUnit.unit, q96 (q104.run i)⟩, q94
                                                 (q104.run i)⟩, q105 i⟩) q109 q115 :); (Transfer.doneBase q104.stage _ q116 :) :); (Transfer.discharge _ _ q31 _ _ q103 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93
                                                 (Type 1) Type) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 (Type 1) Type) q120 :)
                                               have q141 := fun (q1 : ShelfModel.Stage) => have q139 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q137 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2
                                                 (q5.run i))) (q7 : Rep q5.stage S q6) => have q16 := (fun (q8 : NSA.Obj.El U) (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run i))) (q11 : Rep q9.stage q8 q10) =>
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                                                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ S _ (fun i => q6 (q9.run i)) q12 (Rep.reidx q7 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 ρ.1.2) U _ q8 _ q10 q13 q11 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q14 :) :); have q17 := (@Transfer.tr_all q5.stage U (fun i => q2 (q5.run i)) (fun i => i ∈ S)
                                                 (fun i i_1 => i_1 ∈ q6 i) (Rep.reidx q3 q5) q16 :); have q136 := (fun (q18 : Reidx q5.stage) (q19 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q18.run i))), i_1 ∈ q6 (q18.run i)) =>
                                                 have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q5) q18) :);
                                                 have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q23 (@Transfer.tr_std q18.stage Type Bool) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 → ρ.2) _ _ q24 :); have q134 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q18.stage R q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ q20
                                                 (@Transfer.Prog.models_empty q18.stage) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q5.run (q18.run i)) → Bool) q22 q25 :);
                                                 have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q133 := (fun (q28 : Reidx q18.stage) (q29 : (i : ShelfModel.Sample) → q20 (q28.run i) → q2 (q5.run (q18.run
                                                 (q28.run i))) → Bool) (q30 : Rep q28.stage a q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q20 (q28.run i)) (@Transfer.Prog.models_empty q28.stage)
                                                 (Rep.reidx q21 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q18.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
                                                 (Rep.reidx (Rep.reidx q3 q5) q18) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q33 (@Transfer.tr_std q28.stage Type Bool) :);
                                                 have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q5.run (q18.run
                                                 (q28.run i))) → Bool) q32 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q132 := (fun (q38 : Reidx q28.stage) (q39 : (i : ShelfModel.Sample) → q20
                                                 (q28.run (q38.run i)) → q2 (q5.run (q18.run (q28.run (q38.run i)))) → Bool) (q40 : Rep q38.stage x q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q20
                                                 (q28.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q21 q28) q38) :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) q38 :);
                                                 have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q5.run (q18.run (q28.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q42 :);
                                                 have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q43 (@Transfer.tr_std q38.stage Type Bool) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q5.run (q18.run (q28.run (q38.run i)))) → Bool) q41 q45 :);
                                                 have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q20 (q28.run (q38.run i)) → q2
                                                 (q5.run (q18.run (q28.run (q38.run i)))) → Bool) (@Transfer.Prog.models_empty q38.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => q20 (q28.run
                                                 (q38.run i)) → q2 (q5.run (q18.run (q28.run (q38.run i)))) → Bool) q48 q47 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q20 (q28.run (q38.run i))) q43
                                                 (Rep.reidx (Rep.reidx q21 q28) q38) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q6 (q18.run (q28.run (q38.run i)))) q86 (Rep.reidx
                                                 (Rep.reidx (Rep.reidx q7 q18) q28) q38) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Bool) q31 _ a _ (fun i => q29 (q38.run i)) q87
                                                 (@Rep.reidx _ q31 _ a q29 q30 q38) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _ q88 :); have q90 := (@Transfer.Prog.models_push q38.stage
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q31 q31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Type) q4 Transfer.Prog.empty q31) q31) (flipIn S a) (fun i => ⟨⟨PUnit.unit, q20 (q28.run (q38.run i)) → q2 (q5.run (q18.run (q28.run (q38.run i)))) → Bool⟩, q20 (q28.run (q38.run i)) → q2
                                                 (q5.run (q18.run (q28.run (q38.run i)))) → Bool⟩) (fun i => Core.flip fun r i_1 => if i_1 ∈ q6 (q18.run (q28.run (q38.run i))) then q29 (q38.run i) r i_1 else false) q49 q89 :);
                                                 have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ x _ q39 q90 q40 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q31 q31 (flipIn S a) x) _ q91 :);
                                                 have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q122) _ (@Transfer.Prog.models_push _ _ _ q31 _ x _ q39 q86 q40) :); have q124 := (@Transfer.Prog.models_push q38.stage
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q31 q31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Type) q4 Transfer.Prog.empty q31) q31) (flip x) (fun i => ⟨⟨PUnit.unit, q20 (q28.run (q38.run i)) → q2 (q5.run (q18.run (q28.run (q38.run i)))) → Bool⟩, q20 (q28.run (q38.run i)) → q2 (q5.run
                                                 (q18.run (q28.run (q38.run i)))) → Bool⟩) (fun i => Core.flip (q39 i)) q49 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ a _ (fun i => q29 (q38.run i)) q124
                                                 (@Rep.reidx _ q31 _ a q29 q30 q38) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q31 q31 (flip x) a) _ q125 :); have q127 := (Transfer.tr_eq _ _ (HEquiv.eval
                                                 (flipIn S a) x) (HEquiv.eval (flip x) a) _ _ q92 q126 :); have q130 := (fun (q128 : ShelfModel.Sample) => @q0 _ _ (q19 (q28.run (q38.run q128))) (q20 (q28.run (q38.run q128))) (q29
                                                 (q38.run q128)) (q39 q128) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q127 q130) :) :); (Transfer.discharge _ _ q31 _ _ q37 q132 :) :);
                                                 (Transfer.discharge _ _ q31 _ _ q27 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage (Type 1) Type) q134 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q136 :) :);
                                                 (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) q137 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q139 :)
                                               exact Transfer.doneClose _ _ q141); rename_i qc0; clear U R qc0 X lx cost_all S h x a; intro U S h R a x); funext; simp [h,Bool.xor_comm]]
  rfl
