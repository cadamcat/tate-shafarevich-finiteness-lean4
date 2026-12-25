-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Fresh
public import OAI.NumberTheory.ShaFiniteness.Op.Perm
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/-!
# Moving a fresh port
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

variable {A : NSA.Obj.{0}}

namespace Op

def transposition (A : NSA.Obj.{0}) : HPerm (A ×ᵢ A) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) × (delta% ρ.2) ≃ (delta% ρ.2) × (delta% ρ.2)) (fun ρ => Equiv.prodComm (delta% ρ.2) (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) (HPerm (ProdObj A A)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q5 :);
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj A A) _ (fun i => q2 i × q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (ProdObj A A) _ (fun i => q2 i × q2 i) q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q10 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ =>
         ρ.2 × ρ.2 ≃ ρ.2 × ρ.2) (fun ρ => Equiv.prodComm ρ.2 ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (HPerm (ProdObj A A)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q9 :);
         (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q11 :)
       exact Transfer.doneClose _ _ q13))

private lemma transposition_sq : transposition A * transposition A = 1 := by (suffices q0 : ∀ {A : Type}, Equiv.trans (Equiv.prodComm A A) (Equiv.prodComm A A) = Equiv.refl (A × A) from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 let q4 := ProdObj A A
                                                                                 let q5 := transposition A
                                                                                 have q24 := fun (q12 : ShelfModel.Stage) => have q22 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 A q13) => have q15 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Type) (GermKit.U.standard Type) _ A _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ A _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :);
                                                                                   have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q13 i × q13 i) (@Transfer.Prog.models_empty q12) q17 :);
                                                                                   have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q13 i × q13 i) q18 q17 :);
                                                                                   have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q12 ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                   ρ.2 × ρ.2 ≃ ρ.2 × ρ.2) (fun ρ => Equiv.prodComm ρ.2 ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A)
                                                                                   (HPerm q4) (fun i => ⟨PUnit.unit, q13 i⟩) q15 q20 :); (Transfer.doneBase q12 _ q21 :) :);
                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q22 :)
                                                                                 have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _
                                                                                   (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) _ A _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :);
                                                                                   have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 i × q2 i) (@Transfer.Prog.models_empty q1) q8 :);
                                                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 i × q2 i) q9 q8 :);
                                                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 i × q2 i) q10 q8 :);
                                                                                   have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q6 :); have q26 := (@Transfer.Prog.models_push q1
                                                                                   ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv q4 q4) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                                   (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q4) q5 (fun i =>
                                                                                   ⟨⟨⟨PUnit.unit, q2 i × q2 i⟩, q2 i × q2 i⟩, q2 i × q2 i⟩) (fun i => Equiv.prodComm (q2 i) (q2 i)) q11 q25 :); have q27 := (@Transfer.Prog.models_push q1
                                                                                   ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv q4 q4) (Transfer.Prog.push
                                                                                   ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv q4 q4) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                                   (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q4) q4) q5) q5 (fun i =>
                                                                                   ⟨⟨⟨⟨PUnit.unit, q2 i × q2 i⟩, q2 i × q2 i⟩, q2 i × q2 i⟩, Equiv.prodComm (q2 i) (q2 i)⟩) (fun i => Equiv.prodComm (q2 i) (q2 i)) q26 q25 :);
                                                                                   have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q4 q4 q4 q5 q5) _ q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                   (@instOneElHPerm._proof_1 q4) _ q9 :); have q31 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (q5 * q5) _ _ _ q28 q29) (fun (q30 : ShelfModel.Sample) => @q0
                                                                                   (q2 q30)) :); (Transfer.doneBase q1 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
                                                                                 exact Transfer.doneClose _ _ q34); clear A transposition_sq; intro A); ext; all_goals rfl

private lemma transposition_inv : (transposition A)⁻¹ = transposition A := inv_eq_of_mul_eq_one_right transposition_sq

variable [HIdx A] {K G : Type} [Field K] [Group G]

private lemma transposition_move (f : Op A K G) :
    inflate hpFst f * perm (transposition A) = perm (transposition A) * inflate hpSnd f := by
  apply ext; intro i j g
  rw [coeff_mul_perm, coeff_perm_mul, transposition_inv, coeff_inflate, coeff_inflate]
  split_ifs with h k k
  · (suffices q0 : ∀ {A : Type} (f : Matrix A A (MonoidAlgebra K G)) (i j : A × A) (g : G), DFunLike.coe (f (Port.fst.get i) (Port.fst.get (DFunLike.coe (Equiv.prodComm A A) j))).coeff g = DFunLike.coe (f (Port.snd.get (DFunLike.coe
       (Equiv.prodComm A A) i)) (Port.snd.get j)).coeff g from (by
        rename_i qi1 _
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q17 := ProdObj A A
        let q26 : (El (Arr q17 A)) := hpGet hpFst
        let q27 := transposition A
        let q28 := ieval q26 (HEquiv.eval q27 j)
        have q54 := fun (q42 : ShelfModel.Stage) => have q52 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 A q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q43 (@Transfer.Prog.models_empty q42) q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q43 q45 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _
          (fun i => q43 i × q43 i) (@Transfer.Prog.models_empty q42) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q43 i × q43 i) q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 ≃ ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q42 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 × ρ.2 ≃ ρ.2 × ρ.2) (fun ρ => Equiv.prodComm ρ.2 ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A)
          (HPerm q17) (fun i => ⟨PUnit.unit, q43 i⟩) q45 q50 :); (Transfer.doneBase q42 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q52 :)
        let q65 : (El (Arr q17 A)) := hpGet hpSnd
        let q66 := ieval q65 (HEquiv.eval q27 i)
        have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q88 := (fun (q8 : Reidx q1)
          (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage f q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i))
          (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i)) q11 (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q12 :); have q87 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run i)) × q2 (q8.run (q14.run i))) (q16 : Rep q14.stage i q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ A _ (fun i => q2 (q8.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run
          (q14.run i))) q18 (Rep.reidx (Rep.reidx q3 q8) q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q86 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run
          (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))) (q23 : Rep q21.stage j q22) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q14.run (q21.run i))))
          (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q21) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q14.run (q21.run i)))) q29 (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q14) q21) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q2 (q8.run (q14.run (q21.run i))) × q2
          (q8.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q14.run (q21.run i)))) q32 (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q14) q21) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 A A) _ q30 :); have q35 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2)
          (HP q17 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) A) hpFst (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run
          (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run (q21.run i)))⟩) (fun i => Port.fst) q33 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q17 A hpFst) _ q35 :); have q37 := (@Transfer.Prog.models_push q21.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q17 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) A) q26 (fun i =>
          ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run (q21.run i)))⟩) (fun i => Port.fst.get) q33 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ i _
          (fun i => q15 (q21.run i)) q37 (@Rep.reidx _ q17 _ i q15 q16 q21) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 A q26 i) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
          (MonoidAlgebra K G)) (opObj A K G) _ f _ (fun i => q9 (q14.run (q21.run i))) q29 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q9 q10 q14) q21) :); have q41 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj A K G)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) f) (ieval q26 i) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i)))⟩, q9 (q14.run (q21.run i))⟩) (fun i => Port.fst.get (q15 (q21.run i))) q40 q39 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q29 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run (q14.run
          (q21.run i)))) q32 q31 :); have q57 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q17 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q17) q27 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run
          (q14.run (q21.run i)))⟩) (fun i => Equiv.prodComm (q2 (q8.run (q14.run (q21.run i)))) (q2 (q8.run (q14.run (q21.run i))))) q56 q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ j _ q22 q57 q23 :);
          have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q17 q17 q27 j) _ q58 :); have q60 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q17 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q17) A) q26) (HEquiv.eval q27 j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run (q21.run i)))⟩, Port.fst.get⟩) (fun i =>
          DFunLike.coe (Equiv.prodComm (q2 (q8.run (q14.run (q21.run i)))) (q2 (q8.run (q14.run (q21.run i))))) (q22 i)) q37 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 A q26 (HEquiv.eval q27 j)) _ q60 :);
          have q62 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ρ.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
          (MonoidAlgebra K G)) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj A K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) f)
          (ieval q26 i)) q28 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i)))⟩, q9 (q14.run (q21.run i))⟩, Port.fst.get (q15 (q21.run i))⟩) (fun i => Port.fst.get (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q14.run (q21.run i))))
          (q2 (q8.run (q14.run (q21.run i))))) (q22 i))) q41 q61 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 A A) _ q30 :); have q68 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => Port ρ.1.2 ρ.2) (HP q17 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) A) hpSnd (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run
          (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run (q21.run i)))⟩) (fun i => Port.snd) q33 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q17 A hpSnd) _ q68 :);
          have q70 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q17 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q17) A) q65 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run (q21.run i)))⟩) (fun i => Port.snd.get) q33 q69 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q17 q17 q27 i) _ (@Transfer.Prog.models_push _ _ _ q17 _ i _ _ q57 (@Rep.reidx _ q17 _ i q15 q16 q21)) :); have q72 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q17 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) A) q65) (HEquiv.eval q27 i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i))) × q2 (q8.run (q14.run (q21.run i)))⟩, q2 (q8.run (q14.run
          (q21.run i)))⟩, Port.snd.get⟩) (fun i => DFunLike.coe (Equiv.prodComm (q2 (q8.run (q14.run (q21.run i)))) (q2 (q8.run (q14.run (q21.run i))))) (q15 (q21.run i))) q70 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q17 A q65 (HEquiv.eval q27 i)) _ q72 :); have q74 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) A (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj A K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) f) q66 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i)))⟩, q9
          (q14.run (q21.run i))⟩) (fun i => Port.snd.get (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q14.run (q21.run i)))) (q2 (q8.run (q14.run (q21.run i))))) (q15 (q21.run i)))) q40 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q17 A q65 j) _ (@Transfer.Prog.models_push _ _ _ q17 _ j _ q22 q70 q23) :); have q76 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ρ.1.2)
          (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
          (opObj A K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) f) q66) (ieval q65 j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run i)))⟩, q9 (q14.run (q21.run i))⟩, Port.snd.get (DFunLike.coe
          (Equiv.prodComm (q2 (q8.run (q14.run (q21.run i)))) (q2 (q8.run (q14.run (q21.run i))))) (q15 (q21.run i)))⟩) (fun i => Port.snd.get (q22 i)) q74 q75 :); have q84 := (fun (q24 : ShelfModel.Sample → G)
          (q25 : Rep q21.stage g q24) => have q63 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q24 q62 q25 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 A K G qi1 f (ieval q26 i) q28 g) _ q63 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q24 q76 q25 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 A K G qi1 f q66 (ieval q65 j) g) _ q77 :); have q79 := (Transfer.tr_eq _ _
          (coeff f (ieval q26 i) q28 g) (coeff f q66 (ieval q65 j) g) _ _ q64 q78 :); have q82 := (fun (q80 : ShelfModel.Sample) => @q0 (q2 (q8.run (q14.run (q21.run q80)))) (q9 (q14.run (q21.run q80))) (q15 (q21.run q80)) (q22 q80)
          (q24 q80) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q79 q82) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type G) q84 :) :); (Transfer.discharge _ _ q17 _ _ q20 q86 :) :);
          (Transfer.discharge _ _ q17 _ _ q13 q87 :) :); (Transfer.discharge _ _ (opObj A K G) _ _ q7 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :)
        exact Transfer.doneClose _ _ q91); rename_i qc1 _ _; clear A qc1 transposition_move f i j g h k; intro A f i j g); rfl
  · exfalso; (suffices q0 : ∀ {A : Type} (i j : A × A), Port.fst.put i (Port.fst.get (DFunLike.coe (Equiv.prodComm A A) j)) = DFunLike.coe (Equiv.prodComm A A) j → ¬Port.snd.put (DFunLike.coe (Equiv.prodComm A A) i)
                (Port.snd.get j) = j → False from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q4 := GermKit.U.standard Type
                 let q11 := ProdObj A A
                 let q18 := transposition A
                 let q19 := HEquiv.eval q18 j
                 let q20 := ieval (hpGet hpFst) q19
                 have q43 := fun (q31 : ShelfModel.Stage) => have q41 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 A q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q32
                   (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :);
                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q32 i × q32 i) (@Transfer.Prog.models_empty q31) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i =>
                   q32 i × q32 i) q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 × ρ.2 ≃ ρ.2 × ρ.2) (fun ρ =>
                   Equiv.prodComm ρ.2 ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (HPerm q11) (fun i => ⟨PUnit.unit, q32 i⟩) q34 q39 :); (Transfer.doneBase q31 _ q40 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q41 :)
                 have q56 := @hpPut._proof_1 q11 A hpSnd (HEquiv.eval q18 i) (ieval (hpGet hpSnd) j)
                 have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                   have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q6 :); have q81 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2
                   (q8.run i) × q2 (q8.run i)) (q10 : Rep q8.stage i q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                   have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i)) q12 (Rep.reidx q3 q8) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q80 := (fun
                   (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))) (q17 : Rep q15.stage j q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
                   (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run i))) q21 (Rep.reidx
                   (Rep.reidx q3 q8) q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run i))) q24 (Rep.reidx (Rep.reidx q3 q8) q15) :);
                   have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 A A) _ q22 :); have q27 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpFst (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))⟩, q2 (q8.run (q15.run i))⟩) (fun i => Port.fst) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ i _ (fun i => q9 (q15.run i)) q27 (Rep.reidx q10 q15) :);
                   have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q11 A hpFst) _ q27 :); have q30 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q11 A)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) (hpGet hpFst) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))⟩, q2 (q8.run (q15.run i))⟩) (fun i => Port.fst.get) q25 q29 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q21 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type) q4 _ q11 _ (fun i => q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))) q24 q23 :); have q46 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q11 q11)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) q11) q18 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))⟩, q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))⟩) (fun i => Equiv.prodComm (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))) q45 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.1.2) q11 _ j _ q16 q46 q17 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q11 q11 q18 j) _ q47 :); have q49 := (@Transfer.Prog.models_push q15.stage
                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                   (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) (hpGet hpFst)) q19 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))⟩, q2 (q8.run
                   (q15.run i))⟩, Port.fst.get⟩) (fun i => DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))) (q16 i)) q30 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 A
                   (hpGet hpFst) q19) _ q49 :); have q51 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push
                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push
                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpFst) i) q20 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))⟩, q2
                   (q8.run (q15.run i))⟩, Port.fst⟩, q9 (q15.run i)⟩) (fun i => Port.fst.get (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))) (q16 i))) q28 q50 :);
                   have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpPut._proof_1 q11 A hpFst i q20) _ q51 :); have q53 := (Transfer.tr_eq _ _ (hpPut hpFst i q20) q19 _ _ q52 q48 :); have q79 := (fun (q54 : Reidx q15.stage)
                   (q55 : ∀ (i : ShelfModel.Sample), Port.fst.put (q9 (q15.run (q54.run i))) (Port.fst.get (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q16
                   (q54.run i)))) = DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q16 (q54.run i))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
                   (q8.run (q15.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run
                   (q54.run i)))) q57 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q54) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _
                   (fun i => q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run
                   (q15.run (q54.run i)))) q60 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q54) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 A A) _ q58 :); have q63 := (@Transfer.Prog.models_push q54.stage
                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpSnd
                   (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run (q54.run i)))⟩) (fun i => Port.snd) q61 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@HEquiv.eval._proof_1 q11 q11 q18 i) _ (@Transfer.Prog.models_push _ _ _ q11 _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ q18 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q11 _ _ q60 q59)
                   (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q57)) (@Rep.reidx _ q11 _ i _ (Rep.reidx q10 q15) q54)) :); have q65 := (@Transfer.Prog.models_push q54.stage
                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push
                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpSnd) (HEquiv.eval q18 i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run
                   (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run (q54.run i)))⟩, Port.snd⟩) (fun i => DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q9 (q15.run
                   (q54.run i)))) q63 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q11 A hpSnd) _ q63 :); have q67 := (@Transfer.Prog.models_push q54.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                   ρ.1.2 → ρ.2) (Arr q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) (hpGet hpSnd) (fun i => ⟨⟨PUnit.unit, q2 (q8.run
                   (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run (q54.run i)))⟩) (fun i => Port.snd.get) q61 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ j _ (fun i => q16
                   (q54.run i)) q67 (@Rep.reidx _ q11 _ j q16 q17 q54) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 A (hpGet hpSnd) j) _ q68 :); have q70 := (@Transfer.Prog.models_push q54.stage
                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push
                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                   Type) q4 Transfer.Prog.empty q11) A) hpSnd) (HEquiv.eval q18 i)) (ieval (hpGet hpSnd) j) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run
                   (q54.run i)))⟩, Port.snd⟩, DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q9 (q15.run (q54.run i)))⟩) (fun i => Port.snd.get (q16 (q54.run i))) q65 q69 :);
                   have q71 := (Transfer.tr_eq _ _ (hpPut hpSnd (HEquiv.eval q18 i) (ieval (hpGet hpSnd) j)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q70) (@Rep.reidx _ q11 _ j q16 q17 q54) :); have q77 := (fun (q72 : Reidx q54.stage)
                   (q73 : ∀ (i : ShelfModel.Sample), ¬Port.snd.put (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run (q72.run i))))) (q2 (q8.run (q15.run (q54.run (q72.run i)))))) (q9 (q15.run (q54.run (q72.run i)))))
                   (Port.snd.get (q16 (q54.run (q72.run i)))) = q16 (q54.run (q72.run i))) => have q75 := (fun (q74 : ShelfModel.Sample) => q0 _ _ (q55 (q72.run q74)) (q73 q74) :); have q76 := (Transfer.finish _ _
                   (@Transfer.tr_const q72.stage False) q75 :); (Transfer.doneBase q72.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q71) q77 :) :); (Transfer.dischargeProof _ _ _ h _ q53 q79 :) :);
                   (Transfer.discharge _ _ q11 _ _ q14 q80 :) :); (Transfer.discharge _ _ q11 _ _ q7 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
                 exact Transfer.doneClose _ _ q84); rename_i qc2 _ _; clear A qc2 transposition_move f i j h k; intro A i j h k)
    exact k (Prod.ext (congrArg Prod.snd h) rfl)
  · exfalso; (suffices q0 : ∀ {A : Type} (i j : A × A), ¬Port.fst.put i (Port.fst.get (DFunLike.coe (Equiv.prodComm A A) j)) = DFunLike.coe (Equiv.prodComm A A) j → Port.snd.put (DFunLike.coe (Equiv.prodComm A A) i)
                (Port.snd.get j) = j → False from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q4 := GermKit.U.standard Type
                 let q11 := ProdObj A A
                 let q18 := transposition A
                 let q19 := HEquiv.eval q18 j
                 let q20 := ieval (hpGet hpFst) q19
                 have q43 := fun (q31 : ShelfModel.Stage) => have q41 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 A q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q32
                   (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :);
                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q32 i × q32 i) (@Transfer.Prog.models_empty q31) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i =>
                   q32 i × q32 i) q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 × ρ.2 ≃ ρ.2 × ρ.2) (fun ρ =>
                   Equiv.prodComm ρ.2 ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (HPerm q11) (fun i => ⟨PUnit.unit, q32 i⟩) q34 q39 :); (Transfer.doneBase q31 _ q40 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q41 :)
                 have q56 := @hpPut._proof_1 q11 A hpSnd (HEquiv.eval q18 i) (ieval (hpGet hpSnd) j)
                 have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                   have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q6 :); have q81 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2
                   (q8.run i) × q2 (q8.run i)) (q10 : Rep q8.stage i q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                   have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i)) q12 (Rep.reidx q3 q8) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q80 := (fun
                   (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))) (q17 : Rep q15.stage j q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
                   (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run i))) q21 (Rep.reidx
                   (Rep.reidx q3 q8) q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run i))) q24 (Rep.reidx (Rep.reidx q3 q8) q15) :);
                   have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 A A) _ q22 :); have q27 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpFst (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))⟩, q2 (q8.run (q15.run i))⟩) (fun i => Port.fst) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ i _ (fun i => q9 (q15.run i)) q27 (Rep.reidx q10 q15) :);
                   have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q11 A hpFst) _ q27 :); have q30 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q11 A)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) (hpGet hpFst) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))⟩, q2 (q8.run (q15.run i))⟩) (fun i => Port.fst.get) q25 q29 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q21 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                   Type) q4 _ q11 _ (fun i => q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))) q24 q23 :); have q46 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q11 q11)
                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) q11) q18 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run
                   (q15.run i))⟩, q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))⟩) (fun i => Equiv.prodComm (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))) q45 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.1.2) q11 _ j _ q16 q46 q17 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q11 q11 q18 j) _ q47 :); have q49 := (@Transfer.Prog.models_push q15.stage
                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                   (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) (hpGet hpFst)) q19 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))⟩, q2 (q8.run
                   (q15.run i))⟩, Port.fst.get⟩) (fun i => DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))) (q16 i)) q30 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 A
                   (hpGet hpFst) q19) _ q49 :); have q51 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push
                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push
                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpFst) i) q20 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i)) × q2 (q8.run (q15.run i))⟩, q2
                   (q8.run (q15.run i))⟩, Port.fst⟩, q9 (q15.run i)⟩) (fun i => Port.fst.get (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))) (q16 i))) q28 q50 :);
                   have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpPut._proof_1 q11 A hpFst i q20) _ q51 :); have q53 := (Transfer.tr_eq _ _ (hpPut hpFst i q20) q19 _ _ q52 q48 :); have q78 := (fun (q54 : Reidx q15.stage)
                   (q55 : ∀ (i : ShelfModel.Sample), ¬Port.fst.put (q9 (q15.run (q54.run i))) (Port.fst.get (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q16
                   (q54.run i)))) = DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q16 (q54.run i))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
                   (q8.run (q15.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run
                   (q54.run i)))) q57 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q54) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _
                   (fun i => q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run
                   (q15.run (q54.run i)))) q60 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q54) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 A A) _ q58 :); have q63 := (@Transfer.Prog.models_push q54.stage
                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpSnd
                   (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run (q54.run i)))⟩) (fun i => Port.snd) q61 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@HEquiv.eval._proof_1 q11 q11 q18 i) _ (@Transfer.Prog.models_push _ _ _ q11 _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ q18 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q11 _ _ q60 q59)
                   (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q57)) (@Rep.reidx _ q11 _ i _ (Rep.reidx q10 q15) q54)) :); have q65 := (@Transfer.Prog.models_push q54.stage
                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push
                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) hpSnd) (HEquiv.eval q18 i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run
                   (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run (q54.run i)))⟩, Port.snd⟩) (fun i => DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q9 (q15.run
                   (q54.run i)))) q63 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q11 A hpSnd) _ q63 :); have q67 := (@Transfer.Prog.models_push q54.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                   ρ.1.2 → ρ.2) (Arr q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q11) A) (hpGet hpSnd) (fun i => ⟨⟨PUnit.unit, q2 (q8.run
                   (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run (q54.run i)))⟩) (fun i => Port.snd.get) q61 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ j _ (fun i => q16
                   (q54.run i)) q67 (@Rep.reidx _ q11 _ j q16 q17 q54) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 A (hpGet hpSnd) j) _ q68 :); have q70 := (@Transfer.Prog.models_push q54.stage
                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push
                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q11 A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                   Type) q4 Transfer.Prog.empty q11) A) hpSnd) (HEquiv.eval q18 i)) (ieval (hpGet hpSnd) j) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run (q54.run i))) × q2 (q8.run (q15.run (q54.run i)))⟩, q2 (q8.run (q15.run
                   (q54.run i)))⟩, Port.snd⟩, DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run i)))) (q2 (q8.run (q15.run (q54.run i))))) (q9 (q15.run (q54.run i)))⟩) (fun i => Port.snd.get (q16 (q54.run i))) q65 q69 :);
                   have q71 := (Transfer.tr_eq _ _ (hpPut hpSnd (HEquiv.eval q18 i) (ieval (hpGet hpSnd) j)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q70) (@Rep.reidx _ q11 _ j q16 q17 q54) :); have q77 := (fun (q72 : Reidx q54.stage)
                   (q73 : ∀ (i : ShelfModel.Sample), Port.snd.put (DFunLike.coe (Equiv.prodComm (q2 (q8.run (q15.run (q54.run (q72.run i))))) (q2 (q8.run (q15.run (q54.run (q72.run i)))))) (q9 (q15.run (q54.run (q72.run i))))) (Port.snd.get
                   (q16 (q54.run (q72.run i)))) = q16 (q54.run (q72.run i))) => have q75 := (fun (q74 : ShelfModel.Sample) => q0 _ _ (q55 (q72.run q74)) (q73 q74) :); have q76 := (Transfer.finish _ _
                   (@Transfer.tr_const q72.stage False) q75 :); (Transfer.doneBase q72.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ k _ q71 q77 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q53) q78 :) :);
                   (Transfer.discharge _ _ q11 _ _ q14 q80 :) :); (Transfer.discharge _ _ q11 _ _ q7 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
                 exact Transfer.doneClose _ _ q84); rename_i qc2 _ _; clear A qc2 transposition_move f i j h k; intro A i j h k)
    exact h (Prod.ext rfl (congrArg Prod.fst k))
  · rfl

variable {S : NSA.Obj.{0}} [HIdx S] {p q : HP S A}
    (ho : hpOrth p q)

def swap : Op S K G :=
  inflate (hpPair p q ho) (perm (transposition A))

omit [HIdx S] in
lemma swap_on : Jets.OnPort (hpPair p q ho) (swap ho : Op S K Gate) :=
  ⟨_,rfl⟩

lemma swap_mul (f : Op A K G) : inflate p f * swap ho = swap ho * inflate q f := by
  have := congrArg (inflate (hpPair p q ho)) (transposition_move f)
  rw [inflate_mul, inflate_mul, ← inflate_subport, hpPair_fst,
    ← inflate_subport, hpPair_snd] at this
  exact this

lemma swap_sq : swap ho * swap ho = (1 : Op S K G) := by
  rw [swap, ← inflate_mul, ← perm_mul, transposition_sq, perm_one, inflate_one]

lemma swap_unit : IsUnit (swap ho : Op S K G) :=
  isUnit_iff_exists.mpr ⟨_,swap_sq ho, swap_sq ho⟩

omit [HIdx S]
variable [Nonempty S]

@[simp] lemma pure_swap : (swap ho : Op S K G).Pure := by simp [swap]

variable [NumberField K] (n : ℕˢ)

@[simp] lemma good_swap : (swap ho : Op S K G).Good n := by simp [swap]

@[simp] lemma cost_swap : (swap ho : Op S K G).cost n = 0 := by simp [swap]

end Op

namespace Tape

variable {D : Script} {S : Square D} {t : Tape S} [t.Register]
  [HIdx A] {p q : HP D.S A} {X : t.Cut}

lemma auto_swap (t : Tape S) [t.Register] (I : Set ℕ) (ho : hpOrth p q) :
    t.Auto I (Op.swap ho) :=
  .of_pure (good_swap ..) (pure_swap ..) (swap_unit ..)

lemma Fresh.swap (h : t.Fresh q X) (ho : hpOrth p q) :
    t.Fresh p ((t.act (Op.swap ho)).map X) := by
  rintro _ hr hp ⟨f,rfl⟩
  have hg := (good_swap (K := D.K) (G := Gate) ho D.n).rat
  have hr' : (inflate q f).Rat D.n := by simpa using hr
  have hp' : (inflate q f).Pure := by simpa using hp
  rw [Stable, ← Hom.mul_map, ← t.act_mul hr hg, swap_mul,
    t.act_mul hg hr', Hom.mul_map]
  exact (t.act _).map_mono (h hr' hp' ⟨_,rfl⟩)

end Tape
end OAI.NumberTheory.ShaFiniteness
