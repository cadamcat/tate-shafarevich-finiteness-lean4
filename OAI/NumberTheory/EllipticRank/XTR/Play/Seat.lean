-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import OAI.NumberTheory.EllipticRank.XTR.Play.Page
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Rep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {I U : NSA.Obj.{0}}

def raise (e : Patch I U) (p : HPerm I) : HPerm U :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2))) (fun ρ => Equiv.Perm
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Equiv.Perm.viaEmbedding (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) ↪ (delta% (delta% ρ.1).2)) (Patch I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (HPerm I) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) U) p) e) (HPerm U) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q29 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage p q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q27 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q7.stage U q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ U _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q13 :); have q26 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q15.run i)) ↪ q10
         (q15.run i)) (q17 : Rep q15.stage e q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
         (Rep.reidx q3 q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q10 (q15.run i)) q18 (Rep.reidx q11 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) _ e _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _
         (fun i => q10 (q15.run i)) q22 (Rep.reidx q11 q15) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q15.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.Perm.viaEmbedding ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) U) p) e) (HPerm U) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run
         (q15.run i))⟩, q10 (q15.run i)⟩, q8 (q15.run i)⟩, q16 i⟩) q21 q24 :); (Transfer.doneBase q15.stage _ q25 :) :); (Transfer.discharge _ _ (Patch I U) _ _ q14 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
         (Type 1) Type) q27 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q6 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
       exact Transfer.doneClose _ _ q32))

theorem raise_hit (e : Patch I U) (p i) : raise e p (e i) = e (p i) := by
  (suffices q0 : ∀ {x6 : Type}, ∀ {x7 : Type}, ∀ (x8 : x7 ≃ x7), ∀ (x9 : x7 ↪ x6), ∀ (x10 : x7), @Eq x6 (@DFunLike.coe (x6 ≃ x6) x6 (fun x => x6) _ (Equiv.Perm.viaEmbedding x8 x9) (DFunLike.coe x9 x10)) (DFunLike.coe x9
     (DFunLike.coe x8 x10)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := @HEquiv.eval._proof_1 U U (raise e p) (Patch.eval e i)
      have q55 := fun (q24 : ShelfModel.Stage) => have q53 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q24 I q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q25
        (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :);
        have q52 := (fun (q30 : Reidx q24) (q31 : (i : ShelfModel.Sample) → q25 (q30.run i) ≃ q25 (q30.run i)) (q32 : Rep q30.stage p q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q25 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q26 q30) :); have q50 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q30.stage U q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ U _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q36 :); have q49 := (fun (q38 : Reidx q30.stage) (q39 : (i : ShelfModel.Sample) → q25 (q30.run (q38.run i)) ↪ q33
        (q38.run i)) (q40 : Rep q38.stage e q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q25 (q30.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
        (Rep.reidx q26 q30) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q33 (q38.run i)) q41 (Rep.reidx q34 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q31 (q38.run i)) q42 (Rep.reidx q32 q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) _ e _ q39 q43 q40 :); have q45 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q33 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _
        (fun i => q33 (q38.run i)) q45 (Rep.reidx q34 q38) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q38.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.Perm.viaEmbedding ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) U) p) e) (HPerm U) (fun i => ⟨⟨⟨⟨PUnit.unit, q25 (q30.run
        (q38.run i))⟩, q33 (q38.run i)⟩, q31 (q38.run i)⟩, q39 i⟩) q44 q47 :); (Transfer.doneBase q38.stage _ q48 :) :); (Transfer.discharge _ _ (Patch I U) _ _ q37 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage
        (Type 1) Type) q50 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q29 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q53 :)
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q81 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q7 :); have q80 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2
        (q9.run i)) q12 (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q13 :); have q79 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q4 (q9.run (q15.run i)) ↪ q2 (q9.run
        (q15.run i))) (q17 : Rep q15.stage e q16) => have q77 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q4 (q9.run (q15.run (q18.run i)))) (q20 : Rep q18.stage i q19) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q18) :); have q23 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run (q15.run (q18.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q18) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ U _ (fun i => q2 (q9.run (q15.run (q18.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q18) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q10
        (q15.run (q18.run i))) q57 (Rep.reidx (Rep.reidx q11 q15) q18) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) _ e _ (fun i => q16 (q18.run i)) q58 (@Rep.reidx _ _ _ e q16 q17 q18) :);
        have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q59 :); have q61 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) U) (raise e p) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q15.run
        (q18.run i)))⟩, q2 (q9.run (q15.run (q18.run i)))⟩) (fun i => Equiv.Perm.viaEmbedding (q10 (q15.run (q18.run i))) (q16 (q18.run i))) q23 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch I U) _ e _
        (fun i => q16 (q18.run i)) q57 (@Rep.reidx _ _ _ e q16 q17 q18) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q19 q62 q20 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Patch.eval._proof_1 I U e i) _ q63 :); have q65 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) U)
        (raise e p)) (Patch.eval e i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q18.run i)))⟩, q2 (q9.run (q15.run (q18.run i)))⟩, Equiv.Perm.viaEmbedding (q10 (q15.run (q18.run i))) (q16 (q18.run i))⟩) (fun i => DFunLike.coe (q16
        (q18.run i)) (q19 i)) q61 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run (q15.run (q18.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q18) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ p _ (fun i => q10 (q15.run (q18.run i))) q66 (Rep.reidx (Rep.reidx q11 q15) q18) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ q19 q67 q20 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I p i) _ q68 :); have q70 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ↪ ρ.2))
        (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch I U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) U) e) (HEquiv.eval p i) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q15.run (q18.run i)))⟩, q2 (q9.run (q15.run (q18.run i)))⟩, q16
        (q18.run i)⟩) (fun i => DFunLike.coe (q10 (q15.run (q18.run i))) (q19 i)) q62 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 I U e (HEquiv.eval p i)) _ q70 :); have q72 := (Transfer.tr_eq _ _
        (HEquiv.eval (raise e p) (Patch.eval e i)) (Patch.eval e (HEquiv.eval p i)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q65) q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run (q18.run q73)))) (q4 (q9.run
        (q15.run (q18.run q73)))) (q10 (q15.run (q18.run q73))) (q16 (q18.run q73)) (q19 q73) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q15) q77 :) :);
        (Transfer.discharge _ _ (Patch I U) _ _ q14 q79 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q8 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
      exact Transfer.doneClose _ _ q85); clear I U raise_hit e p i; intro U I p e i); exact Equiv.Perm.viaEmbedding_apply ..

theorem raise_miss {e : Patch I U} (p) {u} (k : ∀ i, u ≠ e i) :
    raise e p u = u := by
  (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : Type}, ∀ {x9 : x8}, ∀ {x10 : x7 ↪ x8}, (∀ (i : x7), ¬x9 = DFunLike.coe x10 i) → ∀ (x12 : x7 ≃ x7), @Eq x8 (@DFunLike.coe (x8 ≃ x8) x8 (fun x => x8) _ (Equiv.Perm.viaEmbedding x12 x10) x9) x9 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q69 := fun (q38 : ShelfModel.Stage) => have q67 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 I q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q39
        (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q39 q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q42 :);
        have q66 := (fun (q44 : Reidx q38) (q45 : (i : ShelfModel.Sample) → q39 (q44.run i) ≃ q39 (q44.run i)) (q46 : Rep q44.stage p q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q39 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :); have q64 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q44.stage U q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ U _ q47 q49 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q50 :); have q63 := (fun (q52 : Reidx q44.stage) (q53 : (i : ShelfModel.Sample) → q39 (q44.run (q52.run i)) ↪ q47
        (q52.run i)) (q54 : Rep q52.stage e q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q39 (q44.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx
        (Rep.reidx q40 q44) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q47 (q52.run i)) q55 (Rep.reidx q48 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q45 (q52.run i)) q56 (Rep.reidx q46 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) _ e _ q53 q57 q54 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q47 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q48 q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _
        (fun i => q47 (q52.run i)) q59 (Rep.reidx q48 q52) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q60 :); have q62 := (@Transfer.Prog.fits q52.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => Equiv.Perm ρ.1.1.2) (fun ρ => Equiv.Perm.viaEmbedding ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) U) p) e) (HPerm U) (fun i => ⟨⟨⟨⟨PUnit.unit, q39 (q44.run
        (q52.run i))⟩, q47 (q52.run i)⟩, q45 (q52.run i)⟩, q53 i⟩) q58 q61 :); (Transfer.doneBase q52.stage _ q62 :) :); (Transfer.discharge _ _ (Patch I U) _ _ q51 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage
        (Type 1) Type) q64 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q43 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q67 :)
      have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q87 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 U q4) => have q86 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → q4 (q6.run i)) (q8 : Rep q6.stage u q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
        (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q4 (q6.run i)) q9 (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ↪ ρ.2) _ _ q10 :); have q85 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run i)) ↪ q4 (q6.run (q12.run i))) (q14 : Rep q12.stage e q13) => have q25 := (fun (q15 : NSA.Obj.El I)
        (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q6.run (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q4
        (q6.run (q12.run (q16.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch I U) _ e _ (fun i => q13 (q16.run i)) q20 (Rep.reidx q14 q16) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q15 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 I U e q15) _ q22 :); have q24 := (Transfer.tr_eq _ _ _ (Patch.eval e q15) _ _
        (Rep.reidx (Rep.reidx q8 q12) q16) q23 :); (Transfer.tr_not _ _ q24 :) :); have q26 := (Transfer.tr_all _ _ (fun i => u ≠ Patch.eval e i) (fun i i_1 => ¬q7 (q12.run i) = DFunLike.coe (q13 i) i_1) (Rep.reidx
        (Rep.reidx q3 q6) q12) q25 :); have q84 := (fun (q27 : Reidx q12.stage) (q28 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q6.run (q12.run (q27.run i)))), ¬q7 (q12.run (q27.run i)) = DFunLike.coe (q13 (q27.run i)) i_1) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q12.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q27) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q12.run (q27.run i)))) q29 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q27) :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q83 := (fun (q32 : Reidx q27.stage) (q33 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q27.run (q32.run i)))) ≃ q2 (q6.run (q12.run (q27.run
        (q32.run i))))) (q34 : Rep q32.stage p q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q27) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q4
        (q6.run (q12.run (q27.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q4 (q6.run (q12.run (q27.run
        (q32.run i))))) q36 q35 :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q27) q32 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q12.run
        (q27.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q4 (q6.run (q12.run (q27.run (q32.run i))))) q71 q35 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ q33 q72 q34 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch I U) _ e _ (fun i => q13 (q27.run (q32.run i))) q73
        (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q13 q14 q27) q32) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q74 :); have q76 := (@Transfer.Prog.models_push q32.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty U) U) (raise e p) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q12.run (q27.run (q32.run i))))⟩, q4 (q6.run (q12.run (q27.run (q32.run i))))⟩) (fun i => Equiv.Perm.viaEmbedding (q33 i) (q13
        (q27.run (q32.run i)))) q37 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ u _ (fun i => q7 (q12.run (q27.run (q32.run i)))) q76 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q27) q32) :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 U U (raise e p) u) _ q77 :); have q79 := (Transfer.tr_eq _ _ (HEquiv.eval (raise e p) u) _ _ _ q78 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q27) q32) :);
        have q81 := (fun (q80 : ShelfModel.Sample) => q0 (q28 (q32.run q80)) (q33 q80) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q79 q81) :) :); (Transfer.discharge _ _ (HPerm I) _ _ q31 q83 :) :);
        (Transfer.dischargeProof _ _ _ k _ q26 q84 :) :); (Transfer.discharge _ _ (Patch I U) _ _ q11 q85 :) :); (Transfer.discharge _ _ _ _ _ q5 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q87 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
      exact Transfer.doneClose _ _ q91); clear I U raise_miss e p u k; intro I U u e k p)
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨i,h⟩; exact k i h.symm)

abbrev Seats (I : NSA.Obj.{0}) := FieldPatch J I Bank
abbrev Tags (I : NSA.Obj.{0}) := HFin J ×ᵢ I
abbrev spanN (I : NSA.Obj.{0}) := J * hcard I

structure Seating (e : Seats I) : Prop where
  size : accuracy.Mod (hcard I)
  early (t) : hval (e t) < spanN I

theorem seat [fin : HFinite I] (small : accuracy.Mod (hcard I)) :
    ∃ e : Seats I, Seating e := by
  suffices ∃ e : Seats I, ∀ t, hval (e t) < spanN I by
    exact ⟨_,small,this.choose_spec⟩
  have k : spanN I ≤ N := by unfold spanN; (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                            let q4 := Tropic.Step.zero q3
                                            let q5 := Q 506000000
                                            let q6 : (Hy ℝ) := hnatCast (QN 505000000)
                                            let q7 : (Hy ℝ) := hnatCast (hcard I)
                                            let q8 := hnatCast J * q7
                                            let q9 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q7 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                            have q11 := @Cash.Proof.preL _ (Tropic.X.NF.setup q3) q6 _ _ _ 1 q10
                                            have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                            have q13 := Tropic.X.NF.mul q3 q6 q7 q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q3)))) q9 (@Eq.refl (Hy ℝ) q8) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 q7) q12
                                            let q15 := Tropic.Step.two q3
                                            have q16 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
                                            let q17 := Tropic.Step.one q3
                                            have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 505000000) q5 q17) (@Iff.refl _) (Q_gap q16)
                                            let q21 := Q 503000000
                                            have q23 := fun (q20 : Tropic.Good q3 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q3 true true q21) (Tropic.Op.ltNot q3 q4 q21) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero q3 q21 true q20)
                                            have q24 := Tropic.Step.cmp_link q3 (Scale.v (QS 503000000)) q21 q17 (@And.right _ _ (@QS_cmp _)) q23
                                            let q25 := Tropic.Step.cost q3 (Scale.v (QS 503000000))
                                            have q26 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 4 (Tropic.Step.cost q3 q21) 15 rfl rfl
                                            let q27 := Tropic.Mag.join q3 (Tropic.Mag.join q3 q15 q21) (Q 505000000)
                                            have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q27)
                                            have q29 := Tropic.Mag.marked _ _ _ _ _ q26 (Tropic.Mag.rightMark _ _ _ _ q28)
                                            have q30 := Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q3 _ q27 q15 q21 _ (@Tropic.spot_intro q3 _ 3 q21 15 rfl rfl) _ _ q26 (@Tropic.Step.cost_lb q3 q21) q23
                                              (@Tropic.Mag.leftMark q3 q27 q15 q21 q28))
                                            have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q17 15 rfl rfl))) _ q30
                                            have q32 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 1 q17 15 rfl rfl
                                            have q33 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 3 q21 15 rfl rfl
                                            have q34 := @Iff.mp _ (¬Tropic.Cmp q3 q15 q21 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                            have q35 := Tropic.checked q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                               (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                            have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q24 _ q31 q35
                                            have q37 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                                            have q38 := @Iff.mp _ (¬Tropic.Cmp q3 q21 (Q 505000000) q17) (@Iff.refl _) (Q_gap q37)
                                            have q39 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 5 (Q 505000000) 15 rfl rfl
                                            have q40 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 6 (Tropic.Step.cost q3 (Q 505000000)) 15 rfl rfl
                                            have q41 := Tropic.Mag.weak _ _ _ q15 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q3 (Q 505000000)) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.leftMark _ _ _ _ q28)
                                            have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ q27 _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q3 q27 _ _ (Tropic.Mag.rootMark q3 q27))) _ q41
                                            have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q27 _ (@Tropic.Mag.ofOne q3 _ _ q32)) _ q42
                                            have q44 := Tropic.checked q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                               (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                                            have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q39 q38 q24 _ q43 q44
                                            let q47 : (Hy ℝ) := hnatCast (QN 506000000)
                                            have q48 := Tropic.Op.aliasEq q3 (hnatCast (J * hcard I)) q8 (Cash.NSARules.nat_mul J (hcard I))
                                            have q49 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q7 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
                                            have q51 := Tropic.X.NF.scale q3 q8 (hnatCast (J * hcard I)) q9 q9 0 1 0 0 (@Eq.refl Bool true) q48 q13 q50
                                            have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q53 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q52 (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q9)
                                            have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast (J * hcard I)) q47) q51 (Tropic.X.NF.atom q3 q47) q53
                                            have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q60 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q47 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q61 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q59 q60
                                            have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q47 q5) (Tropic.X.NF.atom q3 q47) (Tropic.X.NF.atom q3 q5) q61
                                            have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q47 q5) (@QN_cast _))
                                            have q64 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q65 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))))
                                            have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q52 q64 q65
                                            have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q7 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q7 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps
                                              (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q72 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q70 q71
                                            have q77 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 8 q6 15 rfl rfl
                                            have q78 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 9 q7 15 rfl rfl
                                            have q79 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 10 q8 15 rfl rfl
                                            have q87 := fun (q85 : Tropic.Good q3 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q85)
                                            have q93 := fun (q84 : Tropic.Cmp q3 q15 q25 q17) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q25 15 rfl rfl) _ _ q32 q84 q87 (Tropic.Mag.rootMark q3 q15) :);
                                              have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q15 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q32))) _ q88 :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _
                                              (@Tropic.spot_intro q3 _ 0 q25 15 rfl rfl) _ q89 (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true)) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q32 (@And.right _ _
                                              (@QS_cmp _)) q23 q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q24 _ q91 (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q92 :)
                                            have q94 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 0 q25 15 rfl rfl
                                            have q95 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000))
                                                                                  (Tropic.fork q3 3 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h =>
                                              Tropic.Step.cost q3 (Q 505000000)) fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 2 (Scale.v (QS 503000000)) 15 rfl rfl
                                            have q96 := Tropic.Mag.weak _ _ _ q15 _ _ q94 _ _ q95 (Tropic.Step.cost_ub _ _ q93) q87 (Tropic.Mag.leftMark _ _ _ _ q28)
                                            have q97 := Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.weak q3 _ q27 q21 _ _ q95 q17 _ q32 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q3 q15 q25 _ (Tropic.Step.cost_ub _ _ q93) q87)
                                              (Tropic.Mag.rightMark _ _ _ _ q28))
                                            have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q27 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q32))) _ q97
                                            have q99 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q25 15 rfl rfl) _ q98 (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true))
                                            have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (Q 505000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q105 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q104 q105
                                            have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (Q 505000000)) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 (Q 505000000)) q106
                                            have q108 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q6 _) (@QN_cast _))
                                            have q109 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                            have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q111 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q104 q110 q109
                                            have q112 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q107 q108) q111
                                            have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (Q 505000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q115 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                            have q116 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q104 q115
                                            have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q134 := fun (q1 : ¬J * hcard I ≤ N) => have q57 := (fun (q55 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hnatCast (J * hcard I)) q47)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q3 _ _ _ _)
                                              (@Tropic.Step.sign_cover q3 _ q55)) :); have q58 := (Tropic.X.D.good _ _ q5 _ _ _ q54 (Classical.byContradiction q57) :); have q67 := (Tropic.X.D.plus _ _ _ _ _ _ q58
                                              (Tropic.X.D.good _ _ q5 _ _ _ q62 q63) q66 :); have q75 := (fun (q46 : ¬Tropic.Cmp q3 q15 q5 q8) => have q69 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.small q3 true q5 true q8 q9 q13 q46) q68 :); have q73 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q69 q67 q72) (Tropic.X.NF.atom q3 q5) q59 :); (@Iff.mp (0 < q5)
                                              (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) (@And.left _ _ (@Q_large _)) q73 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75)
                                              (Tropic.Step.cmp_z _ _ _ _ q18) :); have q80 := (Tropic.Mag.ofMul _ _ _ _ q77 _ _ q78 _ _ q79 (@Eq.refl (Hy ℝ) q8) q76 :); have q83 := (fun (q81 : Tropic.Good q3 false false q7) =>
                                              Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Step.prod_right q3 q6 q7 q8 rfl q81) :);
                                              have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q78 _ _ q32 small q83 q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.marked q3 _ q27 _ _ q40 (@Tropic.Mag.rightMark q3 q27 _ _
                                              (Tropic.Mag.rootMark q3 q27))) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q80) _ q101 :); have q127 := (fun (q19 : ¬Tropic.Good q3 false false q6) =>
                                              have q121 := (fun (q103 : ¬Tropic.Cmp q3 q15 q6 (Q 505000000)) => have q114 := (Tropic.X.D.small q3 true q6 true (Q 505000000) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (Q 505000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (Q 505000000)) q103 :);
                                              have q117 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q114 q113) q112 q116 :); have q119 := (Tropic.X.D.doneNeg _ _ _ _ _ q117 (Tropic.X.NF.atom q3 q6) q118 :);
                                              have q120 := (Tropic.Step.sign_zero q3 q6 (Cash.NSARules.nat_nonneg (QN 505000000)) q119 :); (q19 q120 :) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ q39
                                              (Classical.byContradiction q121) q19 (Tropic.Mag.leftMark _ _ _ _ q28) :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ q27 q15 q5 _
                                              (@Tropic.spot_intro q3 _ 7 q5 15 rfl rfl) q8 _ q79 (Classical.byContradiction q75) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.leftMark _ _ _ _ q28)) _ q122 :);
                                              have q124 := (Tropic.Mag.plus _ _ _ _ q102 _ (Tropic.Mag.plus _ _ _ _ q41 _ q123) :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _
                                              (@Tropic.spot_intro q3 _ 7 q5 15 rfl rfl) q18 q24 _ q124 (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true)) :); have q126 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q36 q45) q125 :); (Tropic.Mag.finish _ _ q126 :) :); have q128 := (Tropic.Step.prod_left q3 q6 q7 q8 rfl (Classical.byContradiction q127) :); have q130 := (fun
                                              (q14 : Tropic.Cmp q3 q15 q5 q8) => Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z _ _ _ _ q18) q128 :); have q131 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.small q3 true q5 true q8 q9 q13 q130) q68 :); have q132 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q131 q67 q72) (Tropic.X.NF.atom q3 q5) q59 :);
                                              (@Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) (@And.left _ _ (@Q_large _)) q132 :)
                                            exact Classical.byContradiction q134)
  (suffices q0 : ∀ (capture : ℕ) {I : Type} (capture_1 : ℕ), capture * Nat.card I ≤ capture_1 → ∀ [fin : Finite I], ∃ (e : Fin capture × I ↪ Fin capture_1), ∀ (t : Fin capture × I), (DFunLike.coe e t).val < capture * Nat.card I from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q27 := ProdObj (HFin J) I
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q76 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q4 i)) q9 q11 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat J (hcard I)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (spanN I) _ (fun i => q2 i * Nat.card (q4 i))
        (@Transfer.Prog.models_empty q1) q13 :); have q74 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 (QN 506000000) q7) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q7 q14 q8 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q73 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), q2 (q17.run i) * Nat.card (q4 (q17.run i)) ≤ q7 (q17.run i)) =>
        have q19 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q6 _ I q4 q5 q17))) :); have q72 := (fun
        (q20 : Reidx q17.stage) (q21 : ∀ (i : ShelfModel.Sample), Finite (q4 (q17.run (q20.run i)))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q17.run (q20.run i)))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q17) q20) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _
        (fun i => Fin (q2 (q17.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q17.run (q20.run i))) q24 (Rep.reidx
        (Rep.reidx q5 q17) q20) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q27 _ (fun i => Fin (q2 (q17.run (q20.run i))) × q4 (q17.run
        (q20.run i))) (@Transfer.Prog.models_empty q20.stage) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q7 (q17.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx q8 q17) q20) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q17.run (q20.run i)))) q28 q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q31 :); have q67 := (fun (q33 : NSA.Obj.El (Seats I)) (q34 : Reidx q20.stage) (q35 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q20.run (q34.run i)))) × q4
        (q17.run (q20.run (q34.run i))) ↪ Fin (q7 (q17.run (q20.run (q34.run i))))) (q36 : Rep q34.stage q33 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q17.run (q20.run
        (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q17) q20) q34))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q17.run (q20.run (q34.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q5 q17) q20) q34) :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q65 := (fun (q40 : NSA.Obj.El q27) (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q20.run (q34.run (q41.run i))))) × q4
        (q17.run (q20.run (q34.run (q41.run i))))) (q43 : Rep q41.stage q40 q42) => have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q20) q34) q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _
        (fun i => q2 (q17.run (q20.run (q34.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q17.run (q20.run (q34.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q17) q20) q34) q41 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q17.run (q20.run (q34.run (q41.run i))))) q47 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q27 _ (fun i => Fin (q2 (q17.run (q20.run (q34.run (q41.run i))))) × q4 (q17.run (q20.run (q34.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q50 :);
        have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q20) q34) q41 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q7 (q17.run (q20.run (q34.run (q41.run i)))))
        (@Transfer.Prog.models_empty q41.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q17.run (q20.run
        (q34.run (q41.run i)))))) q51 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q27 Bank) _ q33 _ (fun i => q35 (q41.run i)) q55 (@Rep.reidx _ _ _ q33 q35 q36 q41) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ q40 _ q42 q56 q43 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q27 Bank q33 q40) _ q57 :);
        have q59 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin N) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N) (Patch.eval q33 q40) (fun i => ⟨PUnit.unit, q7 (q17.run
        (q20.run (q34.run (q41.run i))))⟩) (fun i => DFunLike.coe (q35 (q41.run i)) (q42 i)) q53 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N (Patch.eval q33 q40)) _ q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (Patch.eval q33 q40)) _ (fun i => (DFunLike.coe (q35 (q41.run i)) (q42 i)).val) (@Transfer.Prog.models_empty q41.stage) q60 :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat J (hcard I)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q45 (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q6 _ I _ _ (@Transfer.Prog.models_empty q41.stage) q48))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (spanN I) _ (fun i => q2 (q17.run (q20.run (q34.run (q41.run i)))) * Nat.card (q4 (q17.run
        (q20.run (q34.run (q41.run i)))))) q61 q62 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q63 :) :); (@Transfer.tr_all q34.stage q27 (fun i => Fin (q2 (q17.run (q20.run (q34.run i)))) × q4 (q17.run (q20.run
        (q34.run i)))) (fun t => hval (Patch.eval q33 t) < spanN I) (fun i t => (DFunLike.coe (q35 i) t).val < q2 (q17.run (q20.run (q34.run i))) * Nat.card (q4 (q17.run (q20.run (q34.run i))))) q39 q65 :) :);
        have q68 := (@Transfer.tr_ex q20.stage (Seats I) (fun i => Fin (q2 (q17.run (q20.run i))) × q4 (q17.run (q20.run i)) ↪ Fin (q7 (q17.run (q20.run i)))) (fun e => ∀ (t : NSA.Obj.El q27), hval (Patch.eval e t) < spanN I) (fun i e =>
        ∀ (t : Fin (q2 (q17.run (q20.run i))) × q4 (q17.run (q20.run i))), (DFunLike.coe e t).val < q2 (q17.run (q20.run i)) * Nat.card (q4 (q17.run (q20.run i)))) q32 q67 :); have q70 := (fun (q69 : ShelfModel.Sample) => @q0 _ _ _ (q18
        (q20.run q69)) (q21 q69) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q68 q70) :) :); (Transfer.dischargeProof _ _ _ fin _ q19 q72 :) :); (Transfer.dischargeProof _ _ _ k _ q16 q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
      exact Transfer.doneClose _ _ q80); clear I seat fin small k; intro capture I capture k fin)
  rename_i j
  let := Fintype.ofFinite I
  let e : Fin j × I ≃ Fin (j*Nat.card I) :=
    Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])
  exact ⟨e.toEmbedding.trans (Fin.castLEEmb k),fun t => (e t).isLt⟩

def reindex (p : HPerm I) : HPerm (Tags I) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) ≃ Fin (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2))
    (fun ρ => Equiv.prodCongr (Equiv.refl (Fin (delta% (delta% (delta% ρ.1).1).2))) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (delta% ρ.2) ≃ (delta% ρ.2)) (HPerm I) (Transfer.Prog.push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) p) (HPerm (Tags I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q26 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage p q8) => have q24 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q7.stage (QN 505000000) q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
         (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) _ p _ q8 q13 q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q10
         (@Transfer.Prog.models_empty q7.stage) q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin
         (q10 i)) (@Transfer.Prog.models_empty q7.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) q17 (Rep.reidx q3 q7) :);
         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tags I) _ (fun i => Fin (q10 i) × q2 (q7.run i))
         (@Transfer.Prog.models_empty q7.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tags I) _ (fun i => Fin (q10 i) × q2 (q7.run i)) q20 q19 :);
         have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ≃ Fin ρ.1.1.2 × ρ.1.2)
         (fun ρ => Equiv.prodCongr (Equiv.refl (Fin ρ.1.1.2)) ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) p) (HPerm (Tags I)) (fun i => ⟨⟨⟨PUnit.unit, q10 i⟩, q2 (q7.run i)⟩, q8 i⟩) q14 q22 :); (Transfer.doneBase q7.stage _ q23 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q24 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q6 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
       exact Transfer.doneClose _ _ q29))
@[simp] theorem reindex_apply (p : HPerm I) (j i) :
    reindex p (ipair j i) = ipair j (p i) := by (suffices q0 : ∀ (capture : ℕ) {I : Type} (p : I ≃ I) (j : Fin capture) (i : I), DFunLike.coe (Equiv.prodCongr (Equiv.refl (Fin capture)) p) (j, i) = (j, DFunLike.coe p i) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q6 := GermKit.U.standard Type
                                                    let q19 := Tags I
                                                    have q20 := @HEquiv.eval._proof_1 q19 q19 (reindex p) (ipair j i)
                                                    have q56 := fun (q28 : ShelfModel.Stage) => have q54 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 I q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q29
                                                      (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      ρ.1.2 ≃ ρ.2) _ _ q32 :); have q53 := (fun (q34 : Reidx q28) (q35 : (i : ShelfModel.Sample) → q29 (q34.run i) ≃ q29 (q34.run i)) (q36 : Rep q34.stage p q35) => have q51 := (fun
                                                      (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q34.stage (QN 505000000) q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ q37
                                                      (@Transfer.Prog.models_empty q34.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q29 (q34.run i)) q39 (Rep.reidx q30 q34) :);
                                                      have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) _ p _ q35 q40 q36 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q37
                                                      (@Transfer.Prog.models_empty q34.stage) q38 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                      (HFin J) _ (fun i => Fin (q37 i)) (@Transfer.Prog.models_empty q34.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q29 (q34.run i)) q44
                                                      (Rep.reidx q30 q34) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin
                                                      (q37 i) × q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (q37 i) × q29
                                                      (q34.run i)) q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q48 :); have q50 := (@Transfer.Prog.fits q34.stage
                                                      ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ≃ Fin ρ.1.1.2 × ρ.1.2) (fun ρ => Equiv.prodCongr (Equiv.refl (Fin ρ.1.1.2)) ρ.2) (Transfer.Prog.push
                                                      ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                      (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) p) (HPerm q19) (fun i => ⟨⟨⟨PUnit.unit, q37 i⟩, q29 (q34.run i)⟩, q35 i⟩) q41 q49 :); (Transfer.doneBase q34.stage _ q50 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℕ) q51 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q33 q53 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q54 :)
                                                    have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q80 := (fun (q4 : ShelfModel.Sample → Type)
                                                      (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) q6 _ I _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q79 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q4
                                                      (q10.run i) ≃ q4 (q10.run i)) (q12 : Rep q10.stage p q11) => have q77 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q13.run i))))
                                                      (q15 : Rep q13.stage j q14) => have q75 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q4 (q10.run (q13.run (q16.run i)))) (q18 : Rep q16.stage i q17) =>
                                                      have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q10.run (q13.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                                                      (Rep.reidx q3 q10) q13) q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _
                                                      (fun i => Fin (q2 (q10.run (q13.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4
                                                      (q10.run (q13.run (q16.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q13) q16) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
                                                      have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (q2 (q10.run (q13.run (q16.run i)))) × q4 (q10.run (q13.run (q16.run i))))
                                                      (@Transfer.Prog.models_empty q16.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (q2 (q10.run (q13.run (q16.run i)))) × q4 (q10.run
                                                      (q13.run (q16.run i)))) q26 q25 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
                                                      (@Transfer.Prog.models_push _ _ _ q6 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                                                      (Rep.reidx q3 q10) q13) q16)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q13) q16)) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q11 q12 q13) q16)) :);
                                                      have q58 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q19 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                      Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q19) q19) (reindex p) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q10.run (q13.run (q16.run i)))) × q4 (q10.run
                                                      (q13.run (q16.run i)))⟩, Fin (q2 (q10.run (q13.run (q16.run i)))) × q4 (q10.run (q13.run (q16.run i)))⟩) (fun i => Equiv.prodCongr (Equiv.refl (Fin (q2 (q10.run (q13.run (q16.run i))))))
                                                      (q11 (q13.run (q16.run i)))) q27 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin J) _ j _ (fun i => q14 (q16.run i)) q24 (Rep.reidx q15 q16) :);
                                                      have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q17 q59 q18 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin J) I j i) _ q60 :);
                                                      have q62 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q19 (Transfer.Prog.push
                                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q19 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                      Type) q6 Transfer.Prog.empty q19) q19) (reindex p)) (ipair j i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q10.run (q13.run (q16.run i)))) × q4 (q10.run (q13.run (q16.run i)))⟩, Fin (q2 (q10.run
                                                      (q13.run (q16.run i)))) × q4 (q10.run (q13.run (q16.run i)))⟩, Equiv.prodCongr (Equiv.refl (Fin (q2 (q10.run (q13.run (q16.run i)))))) (q11 (q13.run (q16.run i)))⟩) (fun i => (q14
                                                      (q16.run i), q17 i)) q58 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run (q13.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
                                                      (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q13) q16) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run (q13.run (q16.run i)))) q63 (Rep.reidx
                                                      (Rep.reidx (Rep.reidx q5 q10) q13) q16) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) _ p _ (fun i => q11 (q13.run (q16.run i))) q64 (Rep.reidx
                                                      (Rep.reidx q12 q13) q16) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q17 q65 q18 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@HEquiv.eval._proof_1 I I p i) _ q66 :); have q68 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push
                                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (HFin J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                      Type) q6 Transfer.Prog.empty (HFin J)) I) j) (HEquiv.eval p i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q10.run (q13.run (q16.run i))))⟩, q4 (q10.run (q13.run (q16.run i)))⟩, q14 (q16.run i)⟩)
                                                      (fun i => DFunLike.coe (q11 (q13.run (q16.run i))) (q17 i)) q59 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin J) I j (HEquiv.eval p i)) _ q68 :);
                                                      have q70 := (Transfer.tr_eq _ _ (HEquiv.eval (reindex p) (ipair j i)) (ipair j (HEquiv.eval p i)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q62) q69 :); have q73 := (fun
                                                      (q71 : ShelfModel.Sample) => @q0 (q2 (q10.run (q13.run (q16.run q71)))) (q4 (q10.run (q13.run (q16.run q71)))) (q11 (q13.run (q16.run q71))) (q14 (q16.run q71)) (q17 q71) :);
                                                      (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q70 q73) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q10) q13) q75 :) :); (Transfer.discharge _ _ (HFin J) _ _
                                                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q10))) q77 :) :);
                                                      (Transfer.discharge _ _ (HPerm I) _ _ q9 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q82 :)
                                                    exact Transfer.doneClose _ _ q84); clear I reindex_apply p j i; intro capture I p j i); rfl

def bankSpin (e : Seats I) (p : HPerm I) : HPerm Bank := raise e (reindex p)

abbrev IV (I : NSA.Obj.{0}) := I ⟶ᵢ fixed ℤ

/-- Replicate coefficients, zero elsewhere. -/
def stamp (e : Seats I) (v : IV I) : Weights :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) ↪ Fin (delta% ρ.2))) × ((delta% (delta% (delta% ρ.1).1).2) → ℤ)) (fun ρ => Fin
    (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun ρ => Function.extend (DFunLike.coe (delta% (delta% ρ.1).2)) (fun t => (delta% ρ.2) (delta% t.2)) fun x => 0) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin
    (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) ↪ Fin (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℤ) (IV I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin
    (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) ↪ Fin (delta% ρ.2)) (Seats I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) (QN 506000000)) e) v) Weights (by
      (set_option backward.isDefEq.respectTransparency false in
       have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q2 i))
         (@Transfer.Prog.models_empty q1) q9 :); have q40 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q10 q5 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (HFin J) I) _ (fun i => Fin (q2 i) × q4 i)
         (@Transfer.Prog.models_empty q1) q12 :); have q38 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (QN 506000000) q6) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q6
         (@Transfer.Prog.models_empty q1) q7 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin
         (q6 i)) q13 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q16 :); have q37 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Fin (q2 (q18.run i)) × q4 (q18.run i) ↪ Fin (q6 (q18.run i)))
         (q20 : Rep q18.stage e q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q5 q18) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q21 (@Transfer.tr_std q18.stage Type ℤ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :);
         have q36 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → q4 (q18.run (q24.run i)) → ℤ) (q26 : Rep q24.stage v q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ (fun i => q2
         (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q18) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q18.run (q24.run i))) q27
         (Rep.reidx (Rep.reidx q5 q18) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q6 (q18.run (q24.run i))) q28 (Rep.reidx (Rep.reidx q7 q18) q24) :);
         have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) _ e _ (fun i => q19 (q24.run i)) q29 (@Rep.reidx _ _ _ e q19 q20 q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ)
         (IV I) _ v _ q25 q30 q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q6 (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q7 q18) q24))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q32 (@Transfer.tr_std q24.stage Type ℤ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (@Transfer.Prog.fits q24.stage
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Fin ρ.1.1.2 → ℤ) (fun ρ => Function.extend (DFunLike.coe ρ.1.2) (fun t => ρ.2 t.2) fun x => 0) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (IV I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
         (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) (QN 506000000)) e) v) Weights (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q18.run (q24.run i))⟩, q4 (q18.run (q24.run i))⟩, q6 (q18.run (q24.run i))⟩, q19 (q24.run i)⟩, q25 i⟩) q31 q34 :);
         (Transfer.doneBase q24.stage _ q35 :) :); (Transfer.discharge _ _ (IV I) _ _ q23 q36 :) :); (Transfer.discharge _ _ (Seats I) _ _ q17 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
       exact Transfer.doneClose _ _ q44))

variable (e : Seats I)

@[simp] theorem stamp_hit (v t) : stamp e v (e t) = v (isnd t) := by
  (suffices q0 : ∀ (capture capture_1 : ℕ) {I : Type} (e : Fin capture_1 × I ↪ Fin capture) (v : I → ℤ) (t : Fin capture_1 × I), Function.extend (DFunLike.coe e) (fun t => v t.2) (fun x => 0) (DFunLike.coe e t) = v t.2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN 506000000
      let q9 := GermKit.U.standard Type
      let q15 := ProdObj (HFin J) I
      have q38 := @ieval._proof_1 Bank (fixed ℤ) (stamp e v) (Patch.eval e t)
      have q86 := fun (q43 : ShelfModel.Stage) => have q84 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q43 (QN 505000000) q44) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q44
        (@Transfer.Prog.models_empty q43) q45 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HFin J) _ (fun i => Fin (q44 i))
        (@Transfer.Prog.models_empty q43) q51 :); have q82 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q43 I q46) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ q46 q52 q47 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q15 _ (fun i => Fin (q44 i) × q46 i) (@Transfer.Prog.models_empty q43) q54 :);
        have q80 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q43 q4 q48) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q48 (@Transfer.Prog.models_empty q43) q49 :); have q57 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bank _ (fun i => Fin (q48 i)) q55 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q58 :); have q79 := (fun
        (q60 : Reidx q43) (q61 : (i : ShelfModel.Sample) → Fin (q44 (q60.run i)) × q46 (q60.run i) ↪ Fin (q48 (q60.run i))) (q62 : Rep q60.stage e q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ (fun i => q46
        (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q47 q60) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed ℤ) _ (fun i => ℤ) q63 (@Transfer.tr_std q60.stage Type ℤ) :);
        have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q78 := (fun (q66 : Reidx q60.stage) (q67 : (i : ShelfModel.Sample) → q46 (q60.run (q66.run i)) → ℤ) (q68 : Rep q66.stage v q67) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ (fun i => q44 (q60.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q45 q60) q66) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ (fun i => q46 (q60.run (q66.run i))) q69 (Rep.reidx (Rep.reidx q47 q60) q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q48
        (q60.run (q66.run i))) q70 (Rep.reidx (Rep.reidx q49 q60) q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) _ e _ (fun i => q61 (q66.run i)) q71 (@Rep.reidx _ _ _ e q61 q62 q66) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (IV I) _ v _ q67 q72 q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bank _ (fun i => Fin (q48 (q60.run (q66.run i))))
        (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q49 q60) q66))) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed ℤ) _ (fun i => ℤ) q74 (@Transfer.tr_std q66.stage Type ℤ) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :);
        have q77 := (@Transfer.Prog.fits q66.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Fin ρ.1.1.2 → ℤ) (fun ρ => Function.extend (DFunLike.coe ρ.1.2)
        (fun t => ρ.2 t.2) fun x => 0) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (IV I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
        (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) q4) e) v) Weights (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q44 (q60.run (q66.run i))⟩, q46 (q60.run (q66.run i))⟩, q48 (q60.run (q66.run i))⟩, q61 (q66.run i)⟩, q67 i⟩) q73 q76 :);
        (Transfer.doneBase q66.stage _ q77 :) :); (Transfer.discharge _ _ (IV I) _ _ q65 q78 :) :); (Transfer.discharge _ _ (Seats I) _ _ q59 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℕ) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) Type) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℕ) q84 :)
      have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q120 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 (QN 505000000) q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q5
        (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HFin J) _ (fun i => Fin (q5 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q118 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 I q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ q7 q12 q8 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q15 _ (fun i => Fin (q5 i) × q7 i) (@Transfer.Prog.models_empty q1) q14 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bank _ (fun i => Fin (q2 i)) q16 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q19 :); have q117 := (fun (q21 : Reidx q1)
        (q22 : (i : ShelfModel.Sample) → Fin (q5 (q21.run i)) × q7 (q21.run i) ↪ Fin (q2 (q21.run i))) (q23 : Rep q21.stage e q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ (fun i => q7 (q21.run i))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q8 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed ℤ) _ (fun i => ℤ) q24 (@Transfer.tr_std q21.stage Type ℤ) :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q116 := (fun (q27 : Reidx q21.stage) (q28 : (i : ShelfModel.Sample) → q7 (q21.run (q27.run i)) → ℤ) (q29 : Rep q27.stage v q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q5 (q21.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q6 q21) q27) :); have q31 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HFin J) _ (fun i => Fin (q5 (q21.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ (fun i => q7 (q21.run (q27.run i))) q32 (Rep.reidx (Rep.reidx q8 q21) q27) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
        have q115 := (fun (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Fin (q5 (q21.run (q27.run (q35.run i)))) × q7 (q21.run (q27.run (q35.run i)))) (q37 : Rep q35.stage t q36) => have q39 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q21.run (q27.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q21) q27) q35) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bank _ (fun i => Fin (q2 (q21.run (q27.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Type) q9 _ (fixed ℤ) _ (fun i => ℤ) q41 (@Transfer.tr_std q35.stage Type ℤ) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ (fun i => q5 (q21.run (q27.run (q35.run i))))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q21) q27) q35) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ (fun i => q7 (q21.run (q27.run (q35.run i)))) q87 (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q21) q27) q35) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q21.run (q27.run (q35.run i)))) q88 (Rep.reidx (Rep.reidx (Rep.reidx q3 q21) q27) q35) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) _ e _ (fun i => q22 (q27.run (q35.run i))) q89 (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q22 q23 q27) q35) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (IV I) _ v _ (fun i => q28 (q35.run i)) q90 (Rep.reidx q29 q35) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q91 :);
        have q93 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q9
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Bank) (fixed ℤ)) (stamp e v) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q21.run (q27.run (q35.run i))))⟩, ℤ⟩) (fun i => Function.extend (DFunLike.coe (q22 (q27.run
        (q35.run i)))) (fun t => q28 (q35.run i) t.2) fun x => 0) q42 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HFin J) _ (fun i => Fin (q5 (q21.run (q27.run (q35.run i)))))
        (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q21) q27) q35))) :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ I _ (fun i => q7 (q21.run (q27.run (q35.run i)))) q94 (Rep.reidx (Rep.reidx (Rep.reidx q8 q21) q27) q35) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q15 _ (fun i => Fin (q5 (q21.run (q27.run (q35.run i)))) × q7 (q21.run (q27.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Bank _ (fun i => Fin (q2 (q21.run (q27.run (q35.run i))))) q97 q40 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q15 Bank) _ e _ (fun i =>
        q22 (q27.run (q35.run i))) q98 (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q22 q23 q27) q35) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q15 _ t _ q36 q99 q37 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Patch.eval._proof_1 q15 Bank e t) _ q100 :); have q102 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Bank (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty Bank) (fixed ℤ))
        (stamp e v)) (Patch.eval e t) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q21.run (q27.run (q35.run i))))⟩, ℤ⟩, Function.extend (DFunLike.coe (q22 (q27.run (q35.run i)))) (fun t => q28 (q35.run i) t.2) fun x => 0⟩) (fun i => DFunLike.coe (q22
        (q27.run (q35.run i))) (q36 i)) q93 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (HFin J) I t) _ (@Transfer.Prog.models_push _ _ _ q15 _ t _ q36 q95 q37) :); have q104 := (Transfer.Prog.models_push _
        (fun ρ => Type) q9 _ I _ (fun i => q7 (q21.run (q27.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q21) q27) q35) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _
        (fixed ℤ) _ (fun i => ℤ) q104 (@Transfer.tr_std q35.stage Type ℤ) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) _ v _ (fun i => q28 (q35.run i)) q105 (Rep.reidx q29 q35) :);
        have q107 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q9 Transfer.Prog.empty I) (fixed ℤ)) v) (isnd t) (fun i => ⟨⟨⟨PUnit.unit, q7 (q21.run (q27.run (q35.run i)))⟩, ℤ⟩, q28
        (q35.run i)⟩) (fun i => (q36 i).2) q106 q103 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ) v (isnd t)) _ q107 :); have q109 := (Transfer.tr_eq _ _ (ieval (stamp e v) (Patch.eval e t)) (ieval v
        (isnd t)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q102) q108 :); have q113 : (∀ (q110 : ShelfModel.Sample), Function.extend (DFunLike.coe (q22 (q27.run (q35.run q110)))) (fun t => q28 (q35.run q110) t.2) (fun x => 0)
                                                                               (DFunLike.coe (q22 (q27.run (q35.run q110))) (q36 q110)) = q28 (q35.run q110) (q36 q110).2) := (fun (q110 : ShelfModel.Sample) => let q111 := (q21.run (q27.run
        (q35.run q110)) :); (@q0 (q2 q111) (q5 q111) (q7 q111) (q22 (q27.run (q35.run q110))) (q28 (q35.run q110)) (q36 q110) :) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q109 q113) :) :);
        (Transfer.discharge _ _ q15 _ _ q34 q115 :) :); (Transfer.discharge _ _ (IV I) _ _ q26 q116 :) :); (Transfer.discharge _ _ (Seats I) _ _ q20 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q122 :)
      exact Transfer.doneClose _ _ q124); clear I e stamp_hit v t; intro capture capture I e v t); exact e.injective.extend_apply ..

theorem stamp_miss (v b) (k : ∀ t, b ≠ e t) : stamp e v b = 0 := by
  (suffices q0 : ∀ (capture : ℕ), ∀ {x7 : Type}, ∀ (x8 : ℕ), ∀ (x9 : Fin x8), ∀ (x10 : Fin capture × x7 ↪ Fin x8), (∀ (t : Fin capture × x7), ¬x9 = DFunLike.coe x10 t) → ∀ (x12 : x7 → ℤ), @Eq ℤ (Function.extend (DFunLike.coe x10) (fun t =>
     x12 t.2) (fun x => 0) x9) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q9 := QN 506000000
      let q16 := ProdObj (HFin J) I
      have q101 := fun (q58 : ShelfModel.Stage) => have q99 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q58 (QN 505000000) q59) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q59
        (@Transfer.Prog.models_empty q58) q60 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _ (fun i => Fin (q59 i))
        (@Transfer.Prog.models_empty q58) q66 :); have q97 := (fun (q61 : ShelfModel.Sample → Type) (q62 : Rep q58 I q61) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q61 q67 q62 :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (q59 i) × q61 i) (@Transfer.Prog.models_empty q58) q69 :);
        have q95 := (fun (q63 : ShelfModel.Sample → ℕ) (q64 : Rep q58 q9 q63) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q63 (@Transfer.Prog.models_empty q58) q64 :); have q72 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q63 i)) q70 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q73 :); have q94 := (fun
        (q75 : Reidx q58) (q76 : (i : ShelfModel.Sample) → Fin (q59 (q75.run i)) × q61 (q75.run i) ↪ Fin (q63 (q75.run i))) (q77 : Rep q75.stage e q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q61
        (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q62 q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q78 (@Transfer.tr_std q75.stage Type ℤ) :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q93 := (fun (q81 : Reidx q75.stage) (q82 : (i : ShelfModel.Sample) → q61 (q75.run (q81.run i)) → ℤ) (q83 : Rep q81.stage v q82) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ (fun i => q59 (q75.run (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q60 q75) q81) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q61 (q75.run (q81.run i))) q84 (Rep.reidx (Rep.reidx q62 q75) q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q63
        (q75.run (q81.run i))) q85 (Rep.reidx (Rep.reidx q64 q75) q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) _ e _ (fun i => q76 (q81.run i)) q86 (@Rep.reidx _ _ _ e q76 q77 q81) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (IV I) _ v _ q82 q87 q83 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q63 (q75.run (q81.run i))))
        (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q64 q75) q81))) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q89 (@Transfer.tr_std q81.stage Type ℤ) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :);
        have q92 := (@Transfer.Prog.fits q81.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Fin ρ.1.1.2 → ℤ) (fun ρ => Function.extend (DFunLike.coe ρ.1.2)
        (fun t => ρ.2 t.2) fun x => 0) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (IV I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)
        (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) q9) e) v) Weights (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q59 (q75.run (q81.run i))⟩, q61 (q75.run (q81.run i))⟩, q63 (q75.run (q81.run i))⟩, q76 (q81.run i)⟩, q82 i⟩) q88 q91 :);
        (Transfer.doneBase q81.stage _ q92 :) :); (Transfer.discharge _ _ (IV I) _ _ q80 q93 :) :); (Transfer.discharge _ _ (Seats I) _ _ q74 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q99 :)
      have q128 := fun (q1 : ShelfModel.Stage) => have q126 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q124 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q122 := (fun
        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q9 q7) => have q120 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q7 (q10.run i))) (q12 : Rep q10.stage b q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q10))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (q2 (q10.run i)) × q4 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) q15 :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q10.run i))) q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage)
        (@Rep.reidx q1 _ _ q9 q7 q8 q10))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q18 :); have q119 := (fun (q20 : Reidx q10.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q20.run i))) × q4
        (q10.run (q20.run i)) ↪ Fin (q7 (q10.run (q20.run i)))) (q22 : Rep q20.stage e q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q10.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage)
        (Rep.reidx (Rep.reidx q3 q10) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q10.run (q20.run i))))
        (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run (q20.run i))) q25 (Rep.reidx (Rep.reidx q5 q10) q20) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q43 := (fun (q28 : NSA.Obj.El q16) (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q20.run (q29.run i)))) × q4 (q10.run
        (q20.run (q29.run i)))) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q10.run (q20.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q20) q29))) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run (q20.run (q29.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q20) q29) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (q2 (q10.run (q20.run (q29.run i)))) × q4 (q10.run (q20.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q7 (q10.run (q20.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q20) q29) :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q10.run (q20.run (q29.run i))))) q35 q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q16 Bank) _ e _ (fun i => q21 (q29.run i)) q38 (@Rep.reidx _ _ _ e q21 q22 q29) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q16 _ q28 _ q30 q39 q31 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q16 Bank e q28) _ q40 :); have q42 := (Transfer.tr_eq _ _ _ (Patch.eval e q28) _ _ (Rep.reidx (Rep.reidx q12 q20) q29) q41 :);
        (Transfer.tr_not _ _ q42 :) :); have q44 := (@Transfer.tr_all q20.stage q16 (fun i => Fin (q2 (q10.run (q20.run i))) × q4 (q10.run (q20.run i))) (fun t => b ≠ Patch.eval e t) (fun i t => ¬q11 (q20.run i) = DFunLike.coe
        (q21 i) t) q27 q43 :); have q118 := (fun (q45 : Reidx q20.stage) (q46 : ∀ (i : ShelfModel.Sample) (t : Fin (q2 (q10.run (q20.run (q45.run i)))) × q4 (q10.run (q20.run (q45.run i)))), ¬q11 (q20.run (q45.run i)) = DFunLike.coe (q21
        (q45.run i)) t) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run (q20.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q20) q45) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q47 (@Transfer.tr_std q45.stage Type ℤ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q117 := (fun
        (q50 : Reidx q45.stage) (q51 : (i : ShelfModel.Sample) → q4 (q10.run (q20.run (q45.run (q50.run i)))) → ℤ) (q52 : Rep q50.stage v q51) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q20) q45) q50 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q7 (q10.run (q20.run (q45.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q10.run (q20.run (q45.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℤ) _ (fun i => ℤ) q56 (@Transfer.tr_std q50.stage Type ℤ) :); have q102 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q20) q45) q50 :);
        have q103 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q45) q50 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ (fun i => q2 (q10.run (q20.run (q45.run (q50.run i)))))
        (@Transfer.Prog.models_empty q50.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q10.run (q20.run (q45.run (q50.run i))))) q104 q102 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q7 (q10.run (q20.run (q45.run (q50.run i))))) q105 q53 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) _ e _ (fun i => q21 (q45.run
        (q50.run i))) q106 (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q21 q22 q45) q50) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (IV I) _ v _ q51 q107 q52 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q101) _ q108 :); have q110 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Bank) (fixed ℤ)) (stamp e v) (fun i => ⟨⟨PUnit.unit, Fin (q7 (q10.run (q20.run (q45.run (q50.run i)))))⟩, ℤ⟩) (fun i => Function.extend (DFunLike.coe (q21
        (q45.run (q50.run i)))) (fun t => q51 i t.2) fun x => 0) q57 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ b _ (fun i => q11 (q20.run (q45.run (q50.run i)))) q110 (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b _ (Rep.reidx q12 q20) q45) q50) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bank (fixed ℤ) (stamp e v) b) _ q111 :); have q113 := (Transfer.tr_eq _ _ (ieval (stamp e v) b) _ _ _ q112
        (@Transfer.tr_std q50.stage ℤ 0) :); have q115 := (fun (q114 : ShelfModel.Sample) => q0 _ _ _ _ (q46 (q50.run q114)) (q51 q114) :); (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q113 q115) :) :); (Transfer.discharge _ _
        (IV I) _ _ q49 q117 :) :); (Transfer.dischargeProof _ _ _ k _ q44 q118 :) :); (Transfer.discharge _ _ (Seats I) _ _ q19 q119 :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty q1) q8)) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q126 :)
      exact Transfer.doneClose _ _ q128); clear I e stamp_miss v b k; intro capture I capture b e k v)
  exact Function.extend_apply' _ _ _ (by rintro ⟨t,h⟩; exact k t h.symm)

theorem bank_cases (b) :
    (∃ j i, b = e (ipair j i)) ∨ ∀ t, b ≠ e t := by
  (suffices q0 : ∀ (capture : ℕ) {I : Type} (capture_1 : ℕ) (b : Fin capture_1) (e : Fin capture × I ↪ Fin capture_1), (∃ j i, b = DFunLike.coe e (j, i)) ∨ ∀ (t : Fin capture × I), ¬b = DFunLike.coe e t from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q12 := HFin J
      let q16 := ProdObj q12 I
      have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q83 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q81 := (fun
        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 (QN 506000000) q7) => have q79 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q7 (q9.run i))) (q11 : Rep q9.stage b q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q12 _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (q2 (q9.run i)) × q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _
        (fun i => Fin (q7 (q9.run i))) q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q7 q8 q9))) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q18 :); have q78 := (fun (q20 : Reidx q9.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q20.run i))) × q4 (q9.run (q20.run i)) ↪ Fin (q7 (q9.run
        (q20.run i)))) (q22 : Rep q20.stage e q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q9.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q9) q20) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q54 := (fun (q25 : NSA.Obj.El q12) (q26 : Reidx q20.stage) (q27 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q20.run (q26.run i)))))
        (q28 : Rep q26.stage q25 q27) => have q52 := (fun (q29 : NSA.Obj.El I) (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → q4 (q9.run (q20.run (q26.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q20) q26) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q9.run (q20.run (q26.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q12 _ (fun i => Fin (q2 (q9.run (q20.run (q26.run (q30.run i))))))
        (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q20) q26) q30 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q20.run
        (q26.run (q30.run i))))) q36 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (q2 (q9.run (q20.run (q26.run
        (q30.run i))))) × q4 (q9.run (q20.run (q26.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q39 :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q20) q26) q30 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q7 (q9.run (q20.run (q26.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q9.run (q20.run (q26.run (q30.run i)))))) q40 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q16 Bank) _ e _
        (fun i => q21 (q26.run (q30.run i))) q44 (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q21 q22 q26) q30) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q12 _ q25 _ (fun i => q27 (q30.run i)) q38
        (@Rep.reidx _ q12 _ q25 q27 q28 q30) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q29 _ q31 q46 q32 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q12 I q25 q29) _ q47 :);
        have q49 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ↪ ρ.2)) (fun ρ => ρ.1.1.2) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q16 Bank)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q16) Bank) e) (ipair q25 q29) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q9.run (q20.run (q26.run
        (q30.run i))))) × q4 (q9.run (q20.run (q26.run (q30.run i))))⟩, Fin (q7 (q9.run (q20.run (q26.run (q30.run i)))))⟩, q21 (q26.run (q30.run i))⟩) (fun i => (q27 (q30.run i), q31 i)) q45 q48 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q16 Bank e (ipair q25 q29)) _ q49 :); (Transfer.tr_eq _ _ _ (Patch.eval e (ipair q25 q29)) _ _ (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b q10 q11 q20) q26) q30) q50 :) :); (@Transfer.tr_ex q26.stage I (fun i => q4 (q9.run (q20.run (q26.run i)))) (fun i => b = Patch.eval e (ipair q25 i)) (fun i i_1 => q10 (q20.run (q26.run i)) = DFunLike.coe (q21
        (q26.run i)) (q27 i, i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q20) q26) q52 :) :); have q55 := (Transfer.tr_ex q12 _ (fun j => ∃ i, b = Patch.eval e (ipair j i)) (fun i j => ∃ i_1, q10 (q20.run i) = DFunLike.coe (q21 i)
        (j, i_1)) q24 q54 :); have q69 := (fun (q56 : NSA.Obj.El q16) (q57 : Reidx q20.stage) (q58 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q20.run (q57.run i)))) × q4 (q9.run (q20.run (q57.run i)))) (q59 : Rep q57.stage q56 q58) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q12 _ (fun i => Fin (q2 (q9.run (q20.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q9) q20) q57))) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q20.run
        (q57.run i)))) q60 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q20) q57) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin
        (q2 (q9.run (q20.run (q57.run i)))) × q4 (q9.run (q20.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q9.run (q20.run
        (q57.run i))))) q63 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q9) q20) q57))) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q16 Bank) _ e _ (fun i => q21 (q57.run i)) q64 (@Rep.reidx _ _ _ e q21 q22 q57) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q16 _ q56 _ q58 q65 q59 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q16 Bank e q56) _ q66 :); have q68 := (Transfer.tr_eq _ _ _ (Patch.eval e q56) _ _ (Rep.reidx (Rep.reidx q11 q20) q57) q67 :);
        (Transfer.tr_not _ _ q68 :) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q12 _ (fun i => Fin (q2 (q9.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q20.run i))) q70 (Rep.reidx (Rep.reidx q5 q9) q20) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (@Transfer.tr_all q20.stage q16 (fun i =>
        Fin (q2 (q9.run (q20.run i))) × q4 (q9.run (q20.run i))) (fun t => b ≠ Patch.eval e t) (fun i t => ¬q10 (q20.run i) = DFunLike.coe (q21 i) t) q72 q69 :); have q76 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q9.run (q20.run q74)))
        (q4 (q9.run (q20.run q74))) (q7 (q9.run (q20.run q74))) (q10 (q20.run q74)) (q21 q74) :); have q77 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q55 q73) q76 :); (Transfer.doneBase q20.stage _ q77 :) :); (Transfer.discharge _ _
        (Seats I) _ _ q19 q78 :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty q1) q8)) q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :)
      exact Transfer.doneClose _ _ q87); clear I e bank_cases b; intro capture I capture b e); apply or_iff_not_imp_left.mpr; simp

theorem stamp_spin (p : HPerm I) (v w : IV I)
    (h : ∀ i, v (p i) = w i) (b) :
    stamp e v (bankSpin e p b) = stamp e w b := by
  unfold bankSpin
  rcases bank_cases e b with ⟨j,i,rfl⟩ | k
  · rw [raise_hit]; simp [h]
  · rw [raise_miss _ k,stamp_miss e _ _ k,stamp_miss e _ _ k]

variable {e}

theorem Seating.le (h : Seating e) : spanN I ≤ N := by
  unfold spanN; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                 let q4 := Tropic.Step.zero q3
                 let q5 := Q 506000000
                 let q6 : (Hy ℝ) := hnatCast (QN 505000000)
                 let q7 : (Hy ℝ) := hnatCast (hcard I)
                 let q8 := hnatCast J * q7
                 let q9 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                   (Tropic.X.NF.setup q3) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q10 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                 have q11 := @Cash.Proof.preL _ (Tropic.X.NF.setup q3) q6 _ _ _ 1 q10
                 have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                 have q13 := Tropic.X.NF.mul q3 q6 q7 q8 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                   (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                   (fixed ℝ)) (Tropic.X.NF.setup q3)))) q9 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 q7) q12
                 let q15 := Tropic.Step.two q3
                 have q16 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
                 let q17 := Tropic.Step.one q3
                 have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 505000000) q5 q17) (@Iff.refl _) (Q_gap q16)
                 let q21 := Q 503000000
                 have q23 := fun (q20 : Tropic.Good q3 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q3 true true q21) (Tropic.Op.ltNot q3 q4 q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q21 true q20)
                 have q24 := Tropic.Step.cmp_link q3 (Scale.v (QS 503000000)) q21 q17 (@And.right _ _ (@QS_cmp _)) q23
                 let q25 := Tropic.Step.cost q3 (Scale.v (QS 503000000))
                 have q26 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 4 (Tropic.Step.cost q3 q21) 15 rfl rfl
                 let q27 := Tropic.Mag.join q3 (Tropic.Mag.join q3 q15 q21) (Q 505000000)
                 have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q27)
                 have q29 := Tropic.Mag.marked _ _ _ _ _ q26 (Tropic.Mag.rightMark _ _ _ _ q28)
                 have q30 := Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q3 _ q27 q15 q21 _ (@Tropic.spot_intro q3 _ 3 q21 15 rfl rfl) _ _ q26 (@Tropic.Step.cost_lb q3 q21) q23 (@Tropic.Mag.leftMark q3 q27 q15 q21 q28))
                 have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q17 15 rfl rfl))) _ q30
                 have q32 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 1 q17 15 rfl rfl
                 have q33 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 3 q21 15 rfl rfl
                 have q34 := @Iff.mp _ (¬Tropic.Cmp q3 q15 q21 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                 have q35 := Tropic.checked q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                    fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 15 3))))))) 15 rfl rfl
                 have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q24 _ q31 q35
                 have q37 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                 have q38 := @Iff.mp _ (¬Tropic.Cmp q3 q21 (Q 505000000) q17) (@Iff.refl _) (Q_gap q37)
                 have q39 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 5 (Q 505000000) 15 rfl rfl
                 have q40 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 6 (Tropic.Step.cost q3 (Q 505000000)) 15 rfl rfl
                 have q41 := Tropic.Mag.weak _ _ _ q15 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q3 (Q 505000000)) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.leftMark _ _ _ _ q28)
                 have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ q27 _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q3 q27 _ _ (Tropic.Mag.rootMark q3 q27))) _ q41
                 have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q27 _ (@Tropic.Mag.ofOne q3 _ _ q32)) _ q42
                 have q44 := Tropic.checked q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                    fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 15 5))))))) 15 rfl rfl
                 have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q39 q38 q24 _ q43 q44
                 let q47 : (Hy ℝ) := hnatCast (QN 506000000)
                 have q48 := Tropic.Op.aliasEq q3 (hnatCast (J * hcard I)) q8 (Cash.NSARules.nat_mul J (hcard I))
                 have q49 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q7
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
                 have q51 := Tropic.X.NF.scale q3 q8 (hnatCast (J * hcard I)) q9 q9 0 1 0 0 (@Eq.refl Bool true) q48 q13 q50
                 have q52 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q9
                 have q53 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q47 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q53 q52
                 have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast (J * hcard I)) q47) q51 (Tropic.X.NF.atom q3 q47) q54
                 have q60 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q61 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q47
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q62 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q60 q61
                 have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q47 q5) (Tropic.X.NF.atom q3 q47) (Tropic.X.NF.atom q3 q5) q62
                 have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q47 q5) (@QN_cast _))
                 have q65 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q9 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q66 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q9 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩)
                   (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))))
                 have q67 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q53 q65 q66
                 have q69 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q7
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q71 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q7
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q72 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q73 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q71 q72
                 have q78 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 8 q6 15 rfl rfl
                 have q79 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 9 q7 15 rfl rfl
                 have q80 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 10 q8 15 rfl rfl
                 have q88 := fun (q86 : Tropic.Good q3 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
                 have q94 := fun (q85 : Tropic.Cmp q3 q15 q25 q17) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q25 15 rfl rfl) _ _ q32 q85 q88 (Tropic.Mag.rootMark q3 q15) :); have q90 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.ofUnit q3 _ q15 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q32))) _ q89 :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q25 15 rfl rfl) _ q90
                   (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true)) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q32 (@And.right _ _ (@QS_cmp _)) q23 q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q24 _ q92
                   (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q93 :)
                 have q95 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 0 q25 15 rfl rfl
                 have q96 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q25) fun h => q17) (Tropic.fork q3 2 (fun h => Scale.v (QS 503000000)) (Tropic.fork q3 3 (fun h => q21)
                                                       fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Q 505000000) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (Q 505000000)) fun h => q5))
                   (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => q7) fun h => q8))) }) 2 (Scale.v (QS 503000000)) 15 rfl rfl
                 have q97 := Tropic.Mag.weak _ _ _ q15 _ _ q95 _ _ q96 (Tropic.Step.cost_ub _ _ q94) q88 (Tropic.Mag.leftMark _ _ _ _ q28)
                 have q98 := Tropic.Mag.plus _ _ _ _ q97 _ (@Tropic.Mag.weak q3 _ q27 q21 _ _ q96 q17 _ q32 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q3 q15 q25 _ (Tropic.Step.cost_ub _ _ q94) q88)
                   (Tropic.Mag.rightMark _ _ _ _ q28))
                 have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q27 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q32))) _ q98
                 have q100 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q25 15 rfl rfl) _ q99 (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true))
                 have q105 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (Q 505000000) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                   (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q106 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q107 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q105 q106
                 have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (Q 505000000)) (Tropic.X.NF.atom q3 q6) (Tropic.X.NF.atom q3 (Q 505000000)) q107
                 have q109 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q6 _) (@QN_cast _))
                 have q110 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))
                 have q111 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q105 q111 q110
                 have q113 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q108 q109) q112
                 have q114 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (Q 505000000) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                   (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q116 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                 have q117 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q105 q116
                 have q119 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q135 := fun (q1 : ¬J * hcard I ≤ N) => have q58 := (fun (q56 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hnatCast (J * hcard I)) q47)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q3 _ _ _ _)
                   (@Tropic.Step.sign_cover q3 _ q56)) :); have q59 := (Tropic.X.D.good _ _ q5 _ _ _ q55 (Classical.byContradiction q58) :); have q68 := (Tropic.X.D.plus _ _ _ _ _ _ q59 (Tropic.X.D.good _ _ q5 _ _ _ q63 q64) q67 :);
                   have q76 := (fun (q46 : ¬Tropic.Cmp q3 q15 q5 q8) => have q70 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small q3 true q5 true q8 q9 q13 q46) q69 :); have q74 := (Tropic.X.D.doneNeg _ _ _ _ _
                   (Tropic.X.D.plus _ _ _ _ _ _ q70 q68 q73) (Tropic.X.NF.atom q3 q5) q60 :); (@Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) (@And.left _ _ (@Q_large _)) q74 :) :);
                   have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.cmp_z _ _ _ _ q18) :); have q81 := (Tropic.Mag.ofMul _ _ _ _ q78 _ _ q79 _ _ q80 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) q77 :);
                   have q84 := (fun (q82 : Tropic.Good q3 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Step.prod_right q3 q6 q7 q8 rfl q82) :);
                   have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ q32 (size h) q84 q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ q101 _ (@Tropic.Mag.marked q3 _ q27 _ _ q40 (@Tropic.Mag.rightMark q3 q27 _ _
                   (Tropic.Mag.rootMark q3 q27))) :); have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q81) _ q102 :); have q128 := (fun (q19 : ¬Tropic.Good q3 false false q6) => have q122 := (fun
                   (q104 : ¬Tropic.Cmp q3 q15 q6 (Q 505000000)) => have q115 := (Tropic.X.D.small q3 true q6 true (Q 505000000) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                   (fixed ℝ)) (Tropic.X.NF.setup q3) (Q 505000000) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (Q 505000000)) q104 :); have q118 := (Tropic.X.D.plus _ _ _ _ _ _
                   (Tropic.X.D.negate _ _ _ _ _ q115 q114) q113 q117 :); have q120 := (Tropic.X.D.doneNeg _ _ _ _ _ q118 (Tropic.X.NF.atom q3 q6) q119 :); have q121 := (Tropic.Step.sign_zero q3 q6 (Cash.NSARules.nat_nonneg
                   (QN 505000000)) q120 :); (q19 q121 :) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ q78 _ _ q39 (Classical.byContradiction q122) q19 (Tropic.Mag.leftMark _ _ _ _ q28) :); have q124 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.weak q3 _ q27 q15 q5 _ (@Tropic.spot_intro q3 _ 7 q5 15 rfl rfl) q8 _ q80 (Classical.byContradiction q76) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.leftMark _ _ _ _ q28)) _ q123 :);
                   have q125 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q41 _ q124) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q3 _ 7 q5 15 rfl rfl) q18 q24 _ q125
                   (@Tropic.checked q3 _ _ 15 rfl (@Eq.refl Bool true)) :); have q127 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q45) q126 :); (Tropic.Mag.finish _ _ q127 :) :);
                   have q129 := (Tropic.Step.prod_left q3 q6 q7 q8 rfl (Classical.byContradiction q128) :); have q131 := (fun (q14 : Tropic.Cmp q3 q15 q5 q8) => Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z _ _ _ _ q18) q129 :);
                   have q132 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small q3 true q5 true q8 q9 q13 q131) q69 :); have q133 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q132 q68 q73) (Tropic.X.NF.atom q3 q5) q60 :);
                   (@Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) (@And.left _ _ (@Q_large _)) q133 :)
                 exact Classical.byContradiction q135)

theorem Seating.span (h : Seating e) :
    (spanN I : ℝˢ) ≼ₐ[accuracy.v] J := by
  unfold spanN; (set_option backward.isDefEq.respectTransparency false in
                 let q2 : (Hy ℝ) := hnatCast (J * hcard I)
                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                 let q6 : (Hy ℝ) := hnatCast (QN 505000000)
                 let q7 : (Hy ℝ) := hnatCast (hcard I)
                 let q8 := hnatCast J * q7
                 let q9 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                   (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                 have q10 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                 have q11 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q6 _ _ _ 1 q10
                 have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                 have q13 := Tropic.X.NF.mul q5 q6 q7 q8 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                   (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                   (fixed ℝ)) (Tropic.X.NF.setup q5)))) q9 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q7) q12
                 have q14 := Tropic.Step.prod_sign q5 q6 q7 q8 rfl false false (Cash.NSARules.nat_nonneg (QN 505000000)) (Cash.NSARules.nat_nonneg (hcard I))
                 have q15 := Tropic.Op.aliasEq q5 q2 q8 (Cash.NSARules.nat_mul J (hcard I))
                 have q16 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                 have q17 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                 have q18 := Tropic.X.NF.scale q5 q8 q2 q9 q9 0 1 0 0 (@Eq.refl Bool true) q15 q13 q17
                 have q19 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good q5 true q2 false q8 q9 q13 q14) q18
                 have q21 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q23 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7
                   (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let q25 := Scale.v (QS 503000000)
                 have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h => q8)) }) 2
                   (Tropic.Step.one q5) 11 rfl rfl
                 have q28 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q27)
                 have q34 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h =>
                   q8)) }) 0 q6 11 rfl rfl
                 have q35 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h =>
                   q8)) }) 3 q7 11 rfl rfl
                 have q36 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h =>
                   q8)) }) 4 q8 11 rfl rfl
                 have q38 := Tropic.Mag.ofUnit q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h => q8)) }) q25
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q28
                 have q46 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h =>
                   q8)) }) 1 q2 11 rfl rfl
                 have q47 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) (Tropic.fork q5 3 (fun h => q7) fun h => q8)) })
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                 have q49 := fun (q1 : ¬Grow (Scale.v accuracy) q2 (hnatCast J)) => have q26 := (fun (q3 : Tropic.Good q5 false false q6) => have q20 := (Tropic.Step.prod_sign q5 q6 q7 q8 rfl true false (Tropic.Step.of_zero q5 q6 true q3)
                   (Cash.NSARules.nat_nonneg (hcard I)) :); have q22 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q5 true q2 true q8 q9 q13 q20) q21 :); have q24 := (Tropic.Step.sign_zero _ _ q19
                   (Tropic.X.D.doneNeg _ _ _ _ _ q22 q18 q23) :); (Tropic.Step.cmp_z q5 q25 q2 q6 q1 q24 :) :); have q33 := (fun (q29 : Tropic.Good q5 false false q7) => have q30 := (Tropic.Step.prod_sign q5 q6 q7 q8 rfl false true
                   (Cash.NSARules.nat_nonneg (QN 505000000)) (Tropic.Step.of_zero q5 q7 true q29) :); have q31 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q5 true q2 true q8 q9 q13 q30) q21 :);
                   have q32 := (Tropic.Step.sign_zero _ _ q19 (Tropic.X.D.doneNeg _ _ _ _ _ q31 q18 q23) :); (Tropic.Step.cmp_z q5 q25 q2 q6 q1 q32 :) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ q34 _ _ q35 _ _ q36 (@Eq.refl (NSA.Obj.El
                   (fixed ℝ)) q8) (Tropic.Step.prod_nz q5 q6 q7 q8 rfl q26 q33) :); have q39 := (Tropic.Mag.ofUnit _ _ q25 _ q37 :); have q42 := (fun (q40 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q8) =>
                   have q41 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small q5 false q2 false q8 q9 q13 q40) q18 :); (Tropic.Step.cmp_z q5 q25 q2 q6 q1 q41 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                   (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q36 (Classical.byContradiction q42) (Tropic.Step.cmp_z q5 q25 q2 q6 q1) (Tropic.Mag.twoMark q5 q25) :); have q44 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.weak q5 _ q25 q25 q7 _ q35 _ _ q27 (@size I e h) q33 (@Tropic.Mag.rootMark q5 q25)) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) _ q44 :);
                   have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q46 q1 q26 _ q45 q47 :); (Tropic.Mag.finish _ _ q48 :)
                 exact Classical.byContradiction q49)

theorem Seating.short (h : Seating e) (v b) (le : spanN I ≤ hval b) :
    stamp e v b = 0 :=
  stamp_miss e v b (by rintro t rfl; exact (h.early t).not_ge le)

end OAI.NumberTheory.RankCircuits.XTR.Player
