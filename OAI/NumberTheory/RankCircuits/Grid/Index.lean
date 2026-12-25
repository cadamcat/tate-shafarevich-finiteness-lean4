-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.NSA.Algebra

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

def FintObj (I : Obj) : Obj := Transfer.Prog.readType ((ρ : PUnit.{1}) × Type _) (fun ρ => Fintype (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)
def DecEqObj (I : Obj) : Obj := Transfer.Prog.readType ((ρ : PUnit.{1}) × Type _) (fun ρ => DecidableEq (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)

class HIdx (I : Obj) where
  idxFin : FintObj I
  idxDec : DecEqObj I

export HIdx (idxFin idxDec)

instance (d : ℕˢ) : HIdx (HFin d) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fintype (Fin (delta% ρ.2))) (fun ρ => inferInstance) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty d) (FintObj (HFin d))
  (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Fintype (Fin ρ.2)) (fun ρ => inferInstance) _ (FintObj (HFin d)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _
                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :); (Transfer.doneBase q1 _ q5 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                           exact Transfer.doneClose _ _ q8))), (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => DecidableEq (Fin (delta% ρ.2))) (fun ρ => inferInstance) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty d) (DecEqObj (HFin d)) (by
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q4 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => ℕ) (fixed ℕ) _ d _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => DecidableEq (Fin ρ.2)) (fun ρ =>
                                                                                      inferInstance) _ (DecEqObj (HFin d)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                      (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :); (Transfer.doneBase q1 _ q5 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                                                                    exact Transfer.doneClose _ _ q8)))⟩



instance (priority := 50) (I : Obj) [HIdx I] : HFinite I := by
  have h : IsHFinite I :=
    Transfer.doneClose _ (IsHFinite I) fun _ => Transfer.dischargeFixed _ _ (GermKit.U.standard (Type _)) I (Type _) (Transfer.tr_std _ _) fun y h =>
      Transfer.discharge _ _ (FintObj I) idxFin (fun i => Fintype (y i))
        (Transfer.Prog.rep_readType _ (fun ρ : (_ : PUnit.{1}) × Type _ => Fintype ρ.2) _ _
          (Transfer.Prog.models_push PUnit.{1} (fun _ => Type _) _ Transfer.Prog.empty I (fun _ => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y' _ =>
        Transfer.doneBase _ _ (Transfer.finish _ _
          (Transfer.Prog.tr_readProp _ (fun ρ : (_ : PUnit.{1}) × Type _ => Finite ρ.2) _ _
            (Transfer.Prog.models_push PUnit.{1} (fun _ => Type _) _ Transfer.Prog.empty I (fun _ => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r)))
          fun i => @Finite.of_fintype _ (y' i))
  exact ⟨h⟩

instance (α : Type*) [Fintype α] [DecidableEq α] : HIdx (fixed α) :=
  ⟨(Transfer.Prog.read PUnit.{1} (fun ρ => Fintype α) (fun ρ => inferInstance) Transfer.Prog.empty (FintObj (fixed α)) (by
       (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        exact Transfer.Prog.fits _ (fun ρ => Fintype α) (fun ρ => inferInstance) _ (FintObj (fixed α)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _
          (Type _) α)))))), 
                     (Transfer.Prog.read PUnit.{1} (fun ρ => DecidableEq α) (fun ρ => inferInstance) Transfer.Prog.empty (DecEqObj (fixed α)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                          exact Transfer.Prog.fits _ (fun ρ => DecidableEq α) (fun ρ => inferInstance) _ (DecEqObj (fixed α)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
                            (@Transfer.tr_std _ (Type _) α))))))⟩

instance {I : Obj.{u}} {J : Obj.{v}} [HIdx I] [HIdx J] : HIdx (I ×ᵢ J) :=
  ⟨(@Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Fintype (delta% (delta% ρ.1).2)) × Fintype (delta% (delta% ρ.1).2)) (fun ρ => Fintype
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Fintype (delta% (delta% ρ.1).2)) × Fintype (delta% (delta% ρ.1).2)) => @inferInstance
    (Fintype ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (@instFintypeProd (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)))
    (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Fintype (delta% (delta% ρ.1).2)) (fun ρ => Fintype (delta% (delta% ρ.1).2)) (FintObj J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Fintype
    (delta% (delta% ρ.1).2)) (FintObj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
    (Type u)) Transfer.Prog.empty I) J) idxFin) idxFin) (FintObj (ProdObj I J)) (by
       (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
          (I := FintObj I) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q20 := (fun (q8 : ShelfModel.Sample → Type v)
          (q9 : Rep q4.stage J q8) => have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Fintype (q8 (q10.run i))) (q12 : Rep q10.stage (I := FintObj J) (α := fun (i : ShelfModel.Sample) => Fintype (q8
          (q10.run i))) idxFin q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
          Fintype ρ.1.2) (FintObj I) _ idxFin _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj J) _ idxFin _ q11 q15 q12 :); have q17 := (Transfer.Prog.fits _
          (fun ρ => Fintype (ρ.1.1.1.2 × ρ.1.1.2)) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Fintype ρ.1.2) × Fintype ρ.1.2) => @inferInstance (Fintype (ρ.1.1.1.2 × ρ.1.1.2))
          (@instFintypeProd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)) _ (FintObj (ProdObj I J)) _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (FintObj J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8
          (@Transfer.Prog.models_empty _) q9)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q20 :) :); (Transfer.discharge _ _ (FintObj I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q23 :)
        exact Transfer.doneClose _ _ q25))), (@Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × DecidableEq (delta% (delta% ρ.1).2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun ρ => DecidableEq ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × DecidableEq (delta% (delta% ρ.1).2)) × DecidableEq (delta% (delta% ρ.1).2)) => @inferInstance (DecidableEq ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (fun (a : (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) => fun (b : (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) => @instDecidableEqProd (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2) a b)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × DecidableEq (delta% (delta% ρ.1).2)) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) idxDec) idxDec) (DecEqObj (ProdObj I J)) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 qi2
                                                  have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q21 := (fun (q4 : Reidx q1)
                                                    (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage (I := DecEqObj I) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) =>
                                                    have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q20 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q4.stage J q8) => have q18 := (fun (q10 : Reidx q4.stage)
                                                    (q11 : (i : ShelfModel.Sample) → DecidableEq (q8 (q10.run i))) (q12 : Rep q10.stage (I := DecEqObj J) (α := fun (i : ShelfModel.Sample) => DecidableEq (q8 (q10.run i))) idxDec q11) =>
                                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                                    (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :);
                                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj I) _ idxDec _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _
                                                    (fun ρ => DecidableEq ρ.1.2) (DecEqObj J) _ idxDec _ q11 q15 q12 :); have q17 := (Transfer.Prog.fits _ (fun ρ => DecidableEq (ρ.1.1.1.2 × ρ.1.1.2)) (fun
                                                    (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × DecidableEq ρ.1.2) × DecidableEq ρ.1.2) => @inferInstance (DecidableEq (ρ.1.1.1.2 × ρ.1.1.2)) (fun (a : ρ.1.1.1.2 × ρ.1.1.2) =>
                                                    fun (b : ρ.1.1.1.2 × ρ.1.1.2) => @instDecidableEqProd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2 a b)) _ (DecEqObj (ProdObj I J)) _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) :); (Transfer.doneBase q10.stage _ q17 :) :);
                                                    (Transfer.discharge _ _ (DecEqObj J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8 (@Transfer.Prog.models_empty _) q9)) q18 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ q7 q20 :) :); (Transfer.discharge _ _ (DecEqObj I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                                    (@Transfer.Prog.models_empty q1) q3)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q23 :)
                                                  exact Transfer.doneClose _ _ q25)))⟩

/-- Endow an arbitrary hyperfinite I with HIdx. Use `letI := HIdx.classical I`
and note the usual caution about composing data instances (non-defeq diamonds). -/
@[implicit_reducible] def HIdx.classical (I : Obj) [i : HFinite I] : HIdx I :=
  ⟨(@Transfer.Prog.read ({ ρ : (_ : PUnit.{1}) × Type _ // Finite (delta% ρ.2) }) (fun ρ => Fintype (delta% (delta% ρ.1).2)) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite (delta% ρ.2) }) => @Fintype.ofFinite (delta% (delta% ρ.1).2)
    (((fun hpb0 => (by
       (set_option backward.isDefEq.respectTransparency false in
        exact @Subtype.property ((_ : PUnit.{1}) × Type _) (fun ρ =>
          Finite ρ.2) hpb0))) : ∀ (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite (delta% ρ.2) }), Finite (delta% (delta% ρ.1).2)) ρ)) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type _) (fun ρ => Finite (delta% ρ.2)) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i) (FintObj I) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q11 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _)
          (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (@Transfer.Prog.models_assumeProof q5.stage ((_ : PUnit.{1}) × Type _) (fun ρ => Finite ρ.2) _
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) q6 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q7 :);
          have q10 := (@Transfer.Prog.fits q5.stage ({ ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) (fun ρ => Fintype ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) => @Fintype.ofFinite ρ.1.2 ρ.2)
          (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type _) (fun ρ => Finite ρ.2) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i) (FintObj I) (fun i => ⟨⟨PUnit.unit, q2
          (q5.run i)⟩, q6 i⟩) q8 q9 :); (Transfer.doneBase q5.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q12 :)
        exact Transfer.doneClose _ _ q14))), (Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => DecidableEq (delta% ρ.2)) (fun ρ => Classical.typeDecidableEq (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (DecEqObj I) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                    (GermKit.U.standard (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q4 :);
                                                    have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type _) (fun ρ => DecidableEq ρ.2) (fun ρ => Classical.typeDecidableEq ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
                                                    (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (DecEqObj I) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q7 :)
                                                  exact Transfer.doneClose _ _ q9)))⟩

instance (I : Obj) : Subsingleton (HIdx I) := by
  constructor
  rintro ⟨f,d⟩ ⟨f',d'⟩
  congr 1 <;> (first
               | (suffices q0 : ∀ (I : Type u_1) (f f' : Fintype I), f = f' from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i)))
                       (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage f' q8) => have q12 := (fun (q10 : ShelfModel.Sample) => q0 (q2
                       (q4.run (q7.run q10))) (q5 (q7.run q10)) (q8 q10) :); have q13 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) q12 :); (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.discharge _ _
                       (FintObj I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q14 :) :); (Transfer.discharge _ _
                       (FintObj I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q18 :)
                     exact Transfer.doneClose _ _ q20); clear I f d f' d'; intro I f f')
               | (suffices q0 : ∀ (I : Type u_1) (d d' : DecidableEq I), d = d' from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i)))
                       (q6 : Rep q4.stage d q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage d' q8) => have q12 := (fun (q10 : ShelfModel.Sample) => q0
                       (q2 (q4.run (q7.run q10))) (q5 (q7.run q10)) (q8 q10) :); have q13 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) q12 :); (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.discharge _ _
                       (DecEqObj I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q14 :) :); (Transfer.discharge _ _
                       (DecEqObj I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q18 :)
                     exact Transfer.doneClose _ _ q20); clear I f d f' d'; intro I d d')) <;> exact Subsingleton.elim ..

instance (I : Obj.{u}) :
    Law (HIdx I) ((internalSpace Dyn.{u}).prod (internalSpace Dyn.{u})) :=
  Law.pull fun i => (@idxFin I i, @idxDec I i)

instance (I : Obj) : AllLegal (HIdx I) :=
  ⟨fun i => legal_all (@idxFin I i, @idxDec I i)⟩

theorem legal_idxFin : Legal (@idxFin) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.{u_1}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : (i : Obj.El ↑I) → HIdx (x i)), Plot (α := fun i => HIdx (x i)) (S := Space.prod (internalSpace Dyn)
    (internalSpace Dyn)) x_1 → Plot (α := fun i => Obj.El (FintObj (x i))) (S := internalSpace Dyn) fun i => idxFin from fun I => plot_fun (α := fun i => Obj) (β := fun i x => [self : HIdx x] → Obj.El (FintObj x)) fun J r x a => plot_fun
    (α := fun i => HIdx (x i)) (β := fun i x_1 => Obj.El (FintObj (x i))) fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j)) (Plot.reindex (α := fun i => Obj) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => Obj)
    (S := internalSpace Dyn) x› r) x_1 ‹Plot (α := fun i => HIdx (x (ieval r i))) (S := Space.prod (internalSpace Dyn) (internalSpace Dyn)) x_1›
  refine fun P I hI i h => (?_ : Plot (α := fun i => Obj.El (FintObj (I i))) (S := internalSpace Dyn) fun i_1 => idxFin)
  exact h.1

theorem legal_idxDec : Legal (@idxDec) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.{u_1}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : (i : Obj.El ↑I) → HIdx (x i)), Plot (α := fun i => HIdx (x i)) (S := Space.prod (internalSpace Dyn)
    (internalSpace Dyn)) x_1 → Plot (α := fun i => Obj.El (DecEqObj (x i))) (S := internalSpace Dyn) fun i => idxDec from fun I => plot_fun (α := fun i => Obj) (β := fun i x => [self : HIdx x] → Obj.El (DecEqObj x)) fun J r x a => plot_fun
    (α := fun i => HIdx (x i)) (β := fun i x_1 => Obj.El (DecEqObj (x i))) fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j)) (Plot.reindex (α := fun i => Obj) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => Obj)
    (S := internalSpace Dyn) x› r) x_1 ‹Plot (α := fun i => HIdx (x (ieval r i))) (S := Space.prod (internalSpace Dyn) (internalSpace Dyn)) x_1›
  refine fun P I hI i h => (?_ : Plot (α := fun i => Obj.El (DecEqObj (I i))) (S := internalSpace Dyn) fun i_1 => idxDec)
  exact h.2

theorem legal_idxMk : Legal (@HIdx.mk) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.{u_1}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : (i : Obj.El ↑I) → Obj.El (FintObj (x i))), Plot (α := fun i => Obj.El (FintObj (x i)))
    (S := internalSpace Dyn) x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (DecEqObj (x i))), Plot (α := fun i => Obj.El (DecEqObj (x i))) (S := internalSpace Dyn) x_2 → Plot (α := fun i => HIdx (x i)) (S := Space.prod (internalSpace Dyn)
    (internalSpace Dyn)) fun i => { idxFin := x_1 i, idxDec := x_2 i } from fun I => plot_fun (α := fun i => Obj) (β := fun i x => Obj.El (FintObj x) → Obj.El (DecEqObj x) → HIdx x) fun J r x a => plot_fun (α := fun i => Obj.El (FintObj
    (x i))) (β := fun i x_1 => Obj.El (DecEqObj (x i)) → HIdx (x i)) fun J_1 r x_1 a => plot_fun (α := fun i => Obj.El (DecEqObj (x (ieval r i)))) (β := fun i x_2 => HIdx (x (ieval r i))) fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r
    (ieval r_1 j))) (Plot.reindex.{u_1 + 2, u_1 + 2} (α := fun j => Obj) (S := internalSpace Dyn) (x := fun (j : Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => Obj) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => Obj)
    (S := internalSpace Dyn) x› r : Plot (α := fun j => Obj) (S := internalSpace Dyn) fun j => x (ieval r j)) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => Obj.El (FintObj (x (ieval r i)))) (S := internalSpace Dyn)
    (x := x_1) ‹Plot (α := fun i => Obj.El (FintObj (x (ieval r i)))) (S := internalSpace Dyn) x_1› r_1) x_2 ‹Plot (α := fun i => Obj.El (DecEqObj (x (ieval r (ieval r_1 i))))) (S := internalSpace Dyn) x_2›
  refine fun P I hI f hf d hd => (?_ : Plot (α := fun i => HIdx (I i)) (S := Space.prod (internalSpace Dyn) (internalSpace Dyn)) fun i => { idxFin := f i, idxDec := d i })
  exact ⟨hf,hd⟩

example : Legal (fun n => idxFin (I := HFin n)) := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_idxFin J) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (legal_idxMk J) (Transfer.Prog.plot_readType
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fintype (Fin ρ.2)) (fun ρ => inferInstance)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => DecidableEq (Fin ρ.2)) (fun ρ => inferInstance)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›)))

end OAI.NumberTheory.RankCircuits.NSA
