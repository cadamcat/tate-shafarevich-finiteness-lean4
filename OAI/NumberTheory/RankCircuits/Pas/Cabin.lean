-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Pas.Axis

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

def Cabin (n : ℕˢ) (T : Obj.{0}) : Obj :=
  (HFin n ×ᵢ fixed Bool) ×ᵢ fixed Bool ×ᵢ T ×ᵢ (fixed (Fin 12) ⟶ᵢ HFin (n*n))

abbrev Air (S : Obj.{0}) (n : ℕˢ) (T : Obj.{0}) : Type :=
  HP S (Cabin n T)

instance {n : ℕˢ} {T : Obj.{0}} [HIdx T] : HIdx (Cabin n T) :=
  ⟨(@Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Fintype (delta% ρ.2)) (fun ρ => Fintype ((Fin (delta% (delta% (delta% ρ.1).1).2) × Bool) × Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin
    ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Fintype (delta% ρ.2)) => @inferInstance (Fintype ((Fin
    (delta% (delta% (delta% ρ.1).1).2) × Bool) × Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))))) (@instFintypeProd (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool)
    (Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) _ (@instFintypeProd Bool ((delta% (delta% ρ.1).2) × (Fin 12 → Fin
    ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) _ (@instFintypeProd (delta% (delta% ρ.1).2) (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))) (delta% ρ.2) _))))
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj T) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) T) idxFin) (FintObj (Cabin n T)) (by
       (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := GermKit.U.standard Type
        let q29 := ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))
        have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q39 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
          (I := FintObj T) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q5.stage)
          (@Transfer.tr_std q5.stage Type Bool) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin 12)) _ (fun i => Fin 12) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type (Fin 12)) :); have q37 := (fun (q8 : ShelfModel.Sample → ℕ)
          (q9 : Rep q5.stage n q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q2
          (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj T) _ idxFin _ q6 q11 q7 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q8 i)) (@Transfer.Prog.models_empty q5.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i =>
          Bool) q14 (@Transfer.tr_std q5.stage Type Bool) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (HFin n) (fixed Bool)) _
          (fun i => Fin (q8 i) × Bool) (@Transfer.Prog.models_empty q5.stage) q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q8 q10 q9 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat n n) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q8 i * q8 i) (@Transfer.Prog.models_empty q5.stage) q22 :);
          have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin (n * n)) _ (fun i => Fin (q8 i * q8 i)) q20 q24 :);
          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed (Fin 12)) (HFin (n * n))) _ (fun i => Fin 12 → Fin (q8 i * q8 i)) q19 q26 :);
          have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q2 (q5.run i) × (Fin 12 → Fin (q8 i * q8 i))) q18 q28 :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (fixed Bool) q29) _ (fun i => Bool × q2 (q5.run i) × (Fin 12 → Fin
          (q8 i * q8 i))) q17 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q8 i) × Bool) × Bool × q2
          (q5.run i) × (Fin 12 → Fin (q8 i * q8 i))) (@Transfer.Prog.models_empty q5.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Fintype
          ((Fin ρ.1.1.2 × Bool) × Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2)))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Fintype ρ.2) => @inferInstance (Fintype ((Fin ρ.1.1.2 × Bool) × Bool × ρ.1.2 × (Fin 12 → Fin
          (ρ.1.1.2 * ρ.1.1.2)))) (@instFintypeProd (Fin ρ.1.1.2 × Bool) (Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) _ (@instFintypeProd Bool (ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) _ (@instFintypeProd ρ.1.2 (Fin 12 → Fin
          (ρ.1.1.2 * ρ.1.1.2)) ρ.2 _)))) _ (FintObj (Cabin n T)) _ q12 q35 :); (Transfer.doneBase q5.stage _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q37 :) :); (Transfer.discharge _ _ (FintObj T) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ T _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
        exact Transfer.doneClose _ _ q43))), (@Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × DecidableEq (delta% ρ.2)) (fun ρ => DecidableEq ((Fin (delta% (delta% (delta% ρ.1).1).2) × Bool) × Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × DecidableEq (delta% ρ.2)) => @inferInstance (DecidableEq ((Fin (delta% (delta% (delta% ρ.1).1).2) × Bool) × Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))))) (fun (a : (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool) × Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) => fun (b : (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool) × Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) => @instDecidableEqProd (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool) (Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) _ (fun (x8 : Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) => fun (x9 : Bool × (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) => @instDecidableEqProd Bool ((delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) _ (fun (x10 : (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) => fun (x11 : (delta% (delta% ρ.1).2) × (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2)))) => @instDecidableEqProd (delta% (delta% ρ.1).2) (Fin 12 → Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))) (delta% ρ.2) _ x10 x11) x8 x9) a b)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => DecidableEq (delta% ρ.2)) (DecEqObj T) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) T) idxDec) (DecEqObj (Cabin n T)) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  let q4 := GermKit.U.standard Type
                                                  let q29 := ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))
                                                  have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q39 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq
                                                    (q2 (q5.run i))) (q7 : Rep q5.stage (I := DecEqObj T) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type Bool) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _
                                                    (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin 12)) _ (fun i => Fin 12)
                                                    (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type (Fin 12)) :); have q37 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q5.stage n q8) =>
                                                    have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _
                                                    (fun i => q2 (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj T) _ idxDec _ q6 q11 q7 :);
                                                    have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q8 i))
                                                    (@Transfer.Prog.models_empty q5.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q14 (@Transfer.tr_std q5.stage Type Bool) :);
                                                    have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (HFin n) (fixed Bool)) _ (fun i => Fin
                                                    (q8 i) × Bool) (@Transfer.Prog.models_empty q5.stage) q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q8 q10 q9 :);
                                                    have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i =>
                                                    q8 i * q8 i) (@Transfer.Prog.models_empty q5.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q4 _ (HFin (n * n)) _ (fun i => Fin (q8 i * q8 i)) q20 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) q4 _ (Arr (fixed (Fin 12)) (HFin (n * n))) _ (fun i => Fin 12 → Fin (q8 i * q8 i)) q19 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
                                                    have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q2 (q5.run i) × (Fin 12 → Fin (q8 i * q8 i))) q18 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                    ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (fixed Bool) q29) _ (fun i => Bool × q2 (q5.run i) × (Fin 12 → Fin
                                                    (q8 i * q8 i))) q17 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _
                                                    (fun i => (Fin (q8 i) × Bool) × Bool × q2 (q5.run i) × (Fin 12 → Fin (q8 i * q8 i))) (@Transfer.Prog.models_empty q5.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                    DecidableEq ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.fits _ (fun ρ => DecidableEq ((Fin ρ.1.1.2 × Bool) × Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2)))) (fun
                                                    (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × DecidableEq ρ.2) => @inferInstance (DecidableEq ((Fin ρ.1.1.2 × Bool) × Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2)))) (fun
                                                    (a : (Fin ρ.1.1.2 × Bool) × Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) => fun (b : (Fin ρ.1.1.2 × Bool) × Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) => @instDecidableEqProd
                                                    (Fin ρ.1.1.2 × Bool) (Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) _ (fun (x9 : Bool × ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) => fun (x10 : Bool × ρ.1.2 × (Fin 12 → Fin
                                                    (ρ.1.1.2 * ρ.1.1.2))) => @instDecidableEqProd Bool (ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) _ (fun (x11 : ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) => fun
                                                    (x12 : ρ.1.2 × (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2))) => @instDecidableEqProd ρ.1.2 (Fin 12 → Fin (ρ.1.1.2 * ρ.1.1.2)) ρ.2 _ x11 x12) x9 x10) a b)) _ (DecEqObj (Cabin n T)) _ q12 q35 :);
                                                    (Transfer.doneBase q5.stage _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q37 :) :); (Transfer.discharge _ _ (DecEqObj T) _ _
                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ T _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
                                                  exact Transfer.doneClose _ _ q43)))⟩

variable {S T : Obj.{0}} {n : ℕˢ}

namespace Air

def mix (a : Air S n T) : HP S (HFin n ×ᵢ fixed Bool) :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (fun ρ => Port (delta% (delta% (delta% (delta% ρ.1).1).1).2) (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool)) (fun ρ => Port.sub (delta% ρ.2) Port.fst) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (HP S
    (Cabin n T)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) n) T) a) (HP S (ProdObj (HFin n) (fixed Bool))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q15 := ProdObj (HFin n) (fixed Bool)
       let q28 := ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))
       have q58 := fun (q1 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin 12)) _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q56 := (fun (q2 : ShelfModel.Sample → Type)
         (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q54 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Fin (q5 i) × Bool) (@Transfer.Prog.models_empty q1) q14 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 q10 q6 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
         ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 i * q5 i) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin
         (n * n)) _ (fun i => Fin (q5 i * q5 i)) q19 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q52 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr (fixed (Fin 12)) (HFin (n * n))) _ (fun i =>
         Fin 12 → Fin (q5 i * q5 i)) q18 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q7 i × (Fin 12 → Fin
         (q5 i * q5 i))) q17 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (fixed Bool) q28) _ (fun i =>
         Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q16 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
         (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q33 :); have q50 := (fun (q35 : Reidx q1) (q36 : (i : ShelfModel.Sample) → Port (q2
         (q35.run i)) ((Fin (q5 (q35.run i)) × Bool) × Bool × q7 (q35.run i) × (Fin 12 → Fin (q5 (q35.run i) * q5 (q35.run i))))) (q37 : Rep q35.stage a q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
         (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q3 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q35.run i)) q38 (Rep.reidx q6 q35) :);
         have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7 (q35.run i)) q39 (Rep.reidx q8 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
         (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) _ a _ q36 q40 q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q6 q35) :);
         have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 (q35.run i))) (@Transfer.Prog.models_empty q35.stage) q43 :);
         have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q44 (@Transfer.tr_std q35.stage Type Bool) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :);
         have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q15 _ (fun i => Fin (q5 (q35.run i)) × Bool) q38 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q47 :);
         have q49 := (@Transfer.Prog.fits q35.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 (Fin ρ.1.1.2 × Bool))
         (fun ρ => Port.sub ρ.2 Port.fst) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q15) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q35.run i)⟩, q5 (q35.run i)⟩, q7 (q35.run i)⟩, q36 i⟩) q41 q48 :); (Transfer.doneBase q35.stage _ q49 :) :); (Transfer.discharge _ _ (HP S (Cabin n T)) _ _ q34 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) Type) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
       exact Transfer.doneClose _ _ q58))

def probe (a : Air S n T) : HP S (fixed Bool) :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (fun ρ => Port (delta% (delta% (delta% (delta% ρ.1).1).1).2) Bool) (fun ρ => Port.sub (delta% ρ.2) (Port.sub Port.snd Port.fst)) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (HP S
    (Cabin n T)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) n) T) a) (HP S (fixed Bool)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q27 := ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))
       have q52 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin 12)) _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q50 := (fun (q2 : ShelfModel.Sample → Type)
         (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (HFin n) (fixed Bool)) _ (fun i => Fin (q5 i) × Bool)
         (@Transfer.Prog.models_empty q1) q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 q10 q6 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q19 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 i * q5 i) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin (n * n)) _ (fun i => Fin (q5 i * q5 i)) q18 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q46 := (fun
         (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr
         (fixed (Fin 12)) (HFin (n * n))) _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q17 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _
         (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q16 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (fixed Bool) q27) _
         (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q15 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i =>
         (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q44 := (fun (q34 : Reidx q1) (q35 : (i : ShelfModel.Sample) → Port
         (q2 (q34.run i)) ((Fin (q5 (q34.run i)) × Bool) × Bool × q7 (q34.run i) × (Fin 12 → Fin (q5 (q34.run i) * q5 (q34.run i))))) (q36 : Rep q34.stage a q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
         q2 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q3 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q34.run i)) q37 (Rep.reidx q6 q34) :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7 (q34.run i)) q38 (Rep.reidx q8 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
         (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) _ a _ q35 q39 q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q37 (@Transfer.tr_std q34.stage Type Bool) :);
         have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q41 :); have q43 := (@Transfer.Prog.fits q34.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
         ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 Bool) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd Port.fst)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ =>
         Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S (fixed Bool)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q34.run i)⟩, q5 (q34.run i)⟩, q7 (q34.run i)⟩, q35 i⟩) q40 q42 :);
         (Transfer.doneBase q34.stage _ q43 :) :); (Transfer.discharge _ _ (HP S (Cabin n T)) _ _ q33 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
       exact Transfer.doneClose _ _ q52))

def tank (a : Air S n T) : HP S T :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (fun ρ => Port (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Port.sub (delta% ρ.2) (Port.sub Port.snd (Port.sub Port.snd Port.fst)))
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (HP S (Cabin n T)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) n) T) a) (HP S T) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q27 := ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))
       have q52 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin 12)) _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q50 := (fun (q2 : ShelfModel.Sample → Type)
         (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (HFin n) (fixed Bool)) _ (fun i => Fin (q5 i) × Bool)
         (@Transfer.Prog.models_empty q1) q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 q10 q6 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q19 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 i * q5 i) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin (n * n)) _ (fun i => Fin (q5 i * q5 i)) q18 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q46 := (fun
         (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr
         (fixed (Fin 12)) (HFin (n * n))) _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q17 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _
         (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q16 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (fixed Bool) q27) _
         (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q15 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i =>
         (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q44 := (fun (q34 : Reidx q1) (q35 : (i : ShelfModel.Sample) → Port
         (q2 (q34.run i)) ((Fin (q5 (q34.run i)) × Bool) × Bool × q7 (q34.run i) × (Fin 12 → Fin (q5 (q34.run i) * q5 (q34.run i))))) (q36 : Rep q34.stage a q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
         q2 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q3 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q34.run i)) q37 (Rep.reidx q6 q34) :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7 (q34.run i)) q38 (Rep.reidx q8 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
         (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) _ a _ q35 q39 q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7 (q34.run i)) q37 (Rep.reidx q8 q34) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Port ρ.1.2 ρ.2) _ _ q41 :); have q43 := (@Transfer.Prog.fits q34.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ =>
         Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd (Port.sub Port.snd Port.fst))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2
         ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S T) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q34.run i)⟩, q5 (q34.run i)⟩, q7 (q34.run i)⟩, q35 i⟩) q40 q42 :); (Transfer.doneBase q34.stage _ q43 :) :);
         (Transfer.discharge _ _ (HP S (Cabin n T)) _ _ q33 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
       exact Transfer.doneClose _ _ q52))

def spare (a : Air S n T) (i : fixed (Fin 12)) : HP S (HFin (n*n)) :=
  Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) × Fin 12) (fun ρ => Port (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (Fin
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) * (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (fun ρ => Port.sub (delta% (delta% ρ.1).2) (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) * (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (delta% ρ.2)))))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port (delta% (delta% (delta% ρ.1).1).2) ((Fin
    (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (fun ρ => Fin 12) (fixed (Fin 12)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type)
    (fun ρ => Port (delta% (delta% (delta% ρ.1).1).2) ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (HP S (Cabin n T)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) n) T) a) i) (HP S (HFin (n * n))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       let q18 := fixed (Fin 12)
       let q24 := HFin (n * n)
       let q29 := ProdObj T (Arr q18 q24)
       have q61 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q57 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
         (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (HFin n) (fixed Bool)) _ (fun i => Fin (q5 i) × Bool) (@Transfer.Prog.models_empty q1) q14 :); have q20 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ n _ q5 q10 q6 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i =>
         q5 i * q5 i) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Fin
         (q5 i * q5 i)) q19 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q55 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ T _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr q18 q24) _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q17 q26 :); have q28 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q16 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj (fixed Bool) q29) _ (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q15 q31 :); have q33 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q33 :);
         have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q34 :); have q53 := (fun (q36 : Reidx q1) (q37 : (i : ShelfModel.Sample) → Port (q2 (q36.run i)) ((Fin (q5 (q36.run i)) × Bool) × Bool × q7
         (q36.run i) × (Fin 12 → Fin (q5 (q36.run i) * q5 (q36.run i))))) (q38 : Rep q36.stage a q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q36.run i)) (@Transfer.Prog.models_empty q36.stage)
         (Rep.reidx q3 q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q36.run i)) q41 (Rep.reidx q6 q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7
         (q36.run i)) q42 (Rep.reidx q8 q36) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) _ a _ q37 q43 q38 :);
         have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 (q36.run i) * q5 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
         (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q6 q36)) (Rep.reidx q6 q36))) :);
         have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Fin (q5 (q36.run i) * q5 (q36.run i))) q41 q47 :);
         have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q48 :); have q51 := (fun (q39 : ShelfModel.Sample → Fin 12) (q40 : Rep q36.stage i q39) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
         Fin 12) q18 _ i _ q39 q44 q40 :); have q50 := (@Transfer.Prog.fits q36.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) × Fin 12)
         (fun ρ => Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2 * ρ.1.1.1.2))) (fun ρ => Port.sub ρ.1.2 (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (ρ.1.1.1.2 * ρ.1.1.1.2)) ρ.2))))) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Fin 12) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type)
         (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (HP S (Cabin n T)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
         (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) i) (HP S q24) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q36.run i)⟩, q5 (q36.run i)⟩, q7 (q36.run i)⟩, q37 i⟩, q39 i⟩) q45 q49 :);
         (Transfer.doneBase q36.stage _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type (Fin 12)) q51 :) :); (Transfer.discharge _ _ (HP S (Cabin n T)) _ _ q35 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
       exact Transfer.doneClose _ _ q61))

def wing (a : Air S n T) (i : fixed (Fin 12)) {m : ℕˢ} (h : m ∣ n*n) : HP S (HFin m) :=
  hpSub (a.spare i) (@Transfer.Prog.read (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) (delta% ρ.2)
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2)))) (fun ρ => Port (Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))) (Fin (delta% (delta% ρ.1).2))) (fun ρ => Classical.choice (((fun hpb0 => (by
                        (set_option backward.isDefEq.respectTransparency false in
                         let q1 := hpb0.val.fst.snd * hpb0.val.fst.snd
                         have q2 := @Finite.of_fintype (Fin hpb0.val.snd) (Fin.fintype hpb0.val.snd)
                         have q3 := @Nat.card_eq_fintype_card (Fin hpb0.val.snd) (Fin.fintype hpb0.val.snd)
                         have q4 := @congrArg _ (ℕ → Prop) _ _ Dvd.dvd (Eq.trans q3 (Fintype.card_fin hpb0.val.snd))
                         have q5 := @Nat.card_eq_fintype_card (Fin q1) (Fin.fintype q1)
                         have q6 := id (congr q4 (Eq.trans q5 (Fintype.card_fin q1)))
                         have q7 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.2 ∣ ρ.1.2 * ρ.1.2) hpb0
                         exact @Port.exists_port _ _ (@Finite.of_fintype (Fin q1) (Fin.fintype q1)) q2
                           (Eq.mpr q6 q7)))) : ∀ (ρ : @Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) (delta% ρ.2) ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2)))), Nonempty (Port (Fin ((delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% (delta% ρ.1).1).2))) (Fin (delta% (delta% ρ.1).2)))) ρ)) (@Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) (delta% ρ.2) ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))) (m ∣ n * n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) m) h) (HP (HFin (n * n)) (HFin m)) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have q25 := @congr ℕ Prop
                         have q26 := @congrArg ℕ (ℕ → Prop)
                         have q27 := @Eq.trans ℕ
                         have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4
                           (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@instMulHy._proof_1 ℕ instMulNat n n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q4 i * q4 i) q6 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                           ρ.1.2 ∣ ρ.2) _ _ q10 :); have q12 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid m (n * n)) _ q11 :); have q29 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), q2 (q13.run i) ∣ q4
                           (q13.run i) * q4 (q13.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q5 q13) :);
                           have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q13.run i)) q15 (Rep.reidx q3 q13) :); have q17 := (@Transfer.Prog.models_assumeProof q13.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
                           (fun ρ => ρ.2 ∣ ρ.1.2 * ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) m) h (fun i => ⟨⟨PUnit.unit, q4
                           (q13.run i)⟩, q2 (q13.run i)⟩) q14 q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q4 (q13.run i) * q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
                           (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q15 (Rep.reidx q5 q13))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (n * n)) _ (fun i => Fin (q4 (q13.run i) * q4 (q13.run i)))
                           (@Transfer.Prog.models_empty q13.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :);
                           have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 (q13.run i))) q20 q22 :);
                           have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q23 :); have q28 := (@Transfer.Prog.fits q13.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // ρ.2 ∣ ρ.1.2 * ρ.1.2 }) (fun ρ => Port (Fin
                           (ρ.1.1.2 * ρ.1.1.2)) (Fin ρ.1.2)) (fun ρ => Classical.choice (Port.exists_port (Eq.mpr (id (q25 (q26 Dvd.dvd (q27 Nat.card_eq_fintype_card (Fintype.card_fin ρ.1.2))) (q27 Nat.card_eq_fintype_card (Fintype.card_fin
                           (ρ.1.1.2 * ρ.1.1.2))))) ρ.2))) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.2 ∣ ρ.1.2 * ρ.1.2) (m ∣ n * n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) m) h) (HP (HFin (n * n)) (HFin m)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q13.run i)⟩, q2 (q13.run i)⟩, q14 i⟩) q17 q24 :);
                           (Transfer.doneBase q13.stage _ q28 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                         exact Transfer.doneClose _ _ q34)))

example (a : Air S n T) : HP S (HFin (n*n)) := a.spare 1

variable (a : Air S n T) (i : fixed (Fin 12))

lemma orth_mix_probe : hpOrth a.mix a.probe := by
  (suffices q0 : ∀ {S : Type} {n : ℕ} {T : Type} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))), Port.Orth (Port.sub a Port.fst) (Port.sub a (Port.sub Port.snd Port.fst)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q16 := ProdObj (HFin n) q13
      let q20 := fixed (Fin 12)
      let q26 := HFin (n * n)
      let q29 := Arr q20 q26
      let q32 := ProdObj T q29
      let q35 := ProdObj q13 q32
      let q43 := HP S (Cabin n T)
      have q103 := fun (q52 : ShelfModel.Stage) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q52) (@Transfer.tr_std q52 Type Bool) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q52) (@Transfer.tr_std q52 Type (Fin 12)) :); have q101 := (fun (q53 : ShelfModel.Sample → Type)
        (q54 : Rep q52 S q53) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q99 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q52 n q55) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q55 (@Transfer.Prog.models_empty q52) q56 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q55 i)) (@Transfer.Prog.models_empty q52) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q62 (@Transfer.tr_std q52 Type Bool) :);
        have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q55 i) × Bool) (@Transfer.Prog.models_empty q52) q64 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q55 i * q55 i) (@Transfer.Prog.models_empty q52) (@Transfer.Prog.rep_read q52 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q52 _ _ _ _ n _ q55 q60 q56)) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin
        (q55 i * q55 i)) q68 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q97 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q52 T q57) => have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q57 (@Transfer.Prog.models_empty q52) q58 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q55 i * q55 i)) q67 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q57 i × (Fin 12 → Fin (q55 i * q55 i))) q66 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q57 i × (Fin 12 → Fin (q55 i * q55 i))) q65 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q55 i) × Bool) × Bool × q57 i × (Fin 12 → Fin (q55 i * q55 i))) q59 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q79 :); have q96 := (fun (q81 : Reidx q52) (q82 : (i : ShelfModel.Sample) → Port (q53 (q81.run i)) ((Fin (q55 (q81.run i)) × Bool) × Bool × q57 (q81.run i) × (Fin 12 → Fin (q55 (q81.run i) * q55 (q81.run i)))))
        (q83 : Rep q81.stage a q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q53 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q54 q81) :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q55 (q81.run i)) q84 (Rep.reidx q56 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q57 (q81.run i)) q85 (Rep.reidx q58 q81) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q82 q86 q83 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q55 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q56 q81) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (HFin n) _ (fun i => Fin (q55 (q81.run i))) (@Transfer.Prog.models_empty q81.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q90 (@Transfer.tr_std q81.stage Type Bool) :);
        have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q55 (q81.run i)) × Bool) q84 q92 :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q93 :); have q95 := (@Transfer.Prog.fits q81.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 (Fin ρ.1.1.2 × Bool)) (fun ρ => Port.sub ρ.2 Port.fst) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ =>
        Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q16) (fun i => ⟨⟨⟨⟨PUnit.unit, q53 (q81.run i)⟩, q55 (q81.run i)⟩, q57 (q81.run i)⟩, q82 i⟩) q87 q94 :);
        (Transfer.doneBase q81.stage _ q95 :) :); (Transfer.discharge _ _ q43 _ _ q80 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q52 Type ℕ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q101 :)
      have q152 := fun (q106 : ShelfModel.Stage) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 Type Bool) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 Type (Fin 12)) :); have q150 := (fun (q107 : ShelfModel.Sample → Type)
        (q108 : Rep q106 S q107) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q107 (@Transfer.Prog.models_empty q106) q108 :); have q148 := (fun (q109 : ShelfModel.Sample → ℕ) (q110 : Rep q106 n q109) =>
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q109 (@Transfer.Prog.models_empty q106) q110 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q109 i)) (@Transfer.Prog.models_empty q106) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q116
        (@Transfer.tr_std q106 Type Bool) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q109 i) × Bool)
        (@Transfer.Prog.models_empty q106) q118 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q109 i * q109 i) (@Transfer.Prog.models_empty q106) (@Transfer.Prog.rep_read q106 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q106 _ _ _ _ n _ q109 q114 q110)) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q109 i * q109 i)) q122 q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q146 := (fun (q111 : ShelfModel.Sample → Type) (q112 : Rep q106 T q111) =>
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q111 (@Transfer.Prog.models_empty q106) q112 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin
        (q109 i * q109 i)) q121 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q111 i × (Fin 12 → Fin
        (q109 i * q109 i))) q120 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q111 i × (Fin 12 → Fin
        (q109 i * q109 i))) q119 q130 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
        (q109 i) × Bool) × Bool × q111 i × (Fin 12 → Fin (q109 i * q109 i))) q113 q132 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q133 :); have q145 := (fun (q135 : Reidx q106)
        (q136 : (i : ShelfModel.Sample) → Port (q107 (q135.run i)) ((Fin (q109 (q135.run i)) × Bool) × Bool × q111 (q135.run i) × (Fin 12 → Fin (q109 (q135.run i) * q109 (q135.run i))))) (q137 : Rep q135.stage a q136) =>
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q107 (q135.run i)) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx q108 q135) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q109 (q135.run i)) q138 (Rep.reidx q110 q135) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q111 (q135.run i)) q139 (Rep.reidx q112 q135) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q136 q140 q137 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _
        (fun i => Bool) q138 (@Transfer.tr_std q135.stage Type Bool) :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q142 :); have q144 := (@Transfer.Prog.fits q135.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 Bool) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd Port.fst))
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
        Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q13) (fun i => ⟨⟨⟨⟨PUnit.unit, q107 (q135.run i)⟩, q109
        (q135.run i)⟩, q111 (q135.run i)⟩, q136 i⟩) q141 q143 :); (Transfer.doneBase q135.stage _ q144 :) :); (Transfer.discharge _ _ q43 _ _ q134 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106
        (Type 1) Type) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type ℕ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q150 :)
      have q167 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q165 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q163 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5 i) × Bool) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 q10 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 i * q5 i)
        (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q5 i * q5 i)) q21 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q161 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7
        (@Transfer.Prog.models_empty q1) q8 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q19 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q18 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q17 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q38 :); have q160 := (fun (q40 : Reidx q1) (q41 : (i : ShelfModel.Sample) → Port (q2 (q40.run i)) ((Fin (q5 (q40.run i)) × Bool) × Bool × q7 (q40.run i) × (Fin 12 → Fin (q5 (q40.run i) * q5 (q40.run i)))))
        (q42 : Rep q40.stage a q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q3 q40) :); have q45 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q6 q40) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 (q40.run i))) (@Transfer.Prog.models_empty q40.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q47
        (@Transfer.tr_std q40.stage Type Bool) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5
        (q40.run i)) × Bool) q44 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q50 (@Transfer.tr_std q40.stage Type Bool) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q103) _ (@Transfer.Prog.models_push _ _ _ q43 _ a _ q41 (@Transfer.Prog.models_push _ _ _ q4 _ T _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q44 (Rep.reidx q6 q40))
        (@Rep.reidx q1 q4 _ T q7 q8 q40)) q42) :); have q105 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q16) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q16) q13) (mix a) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Fin (q5 (q40.run i)) × Bool⟩, Bool⟩) (fun i => Port.sub (q41 i) Port.fst) q51 q104 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q152) _
        (@Transfer.Prog.models_push _ _ _ q43 _ a _ q41 (@Transfer.Prog.models_push _ _ _ q4 _ T _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q44 (Rep.reidx q6 q40)) (@Rep.reidx q1 q4 _ T q7 q8 q40)) q42) :);
        have q154 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S q13) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q16) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q16) q13) (mix a)) (probe a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Fin (q5 (q40.run i)) × Bool⟩, Bool⟩, Port.sub (q41 i) Port.fst⟩) (fun i => Port.sub
        (q41 i) (Port.sub Port.snd Port.fst)) q105 q153 :); have q155 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q154 :); have q158 := (fun (q156 : ShelfModel.Sample) => @q0 (q2 (q40.run q156)) (q5 (q40.run q156))
        (q7 (q40.run q156)) (q41 q156) :); have q159 := (Transfer.finish (hpOrth (mix a) (probe a)) _ q155 q158 :); (Transfer.doneBase q40.stage _ q159 :) :); (Transfer.discharge _ _ q43 _ _ q39 q160 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q163 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q165 :)
      exact Transfer.doneClose _ _ q167); clear S T n a orth_mix_probe; intro S n T a)
  exact (Port.fst_orth_snd.sub_right _).inside _

lemma orth_mix_tank : hpOrth a.mix a.tank := by
  (suffices q0 : ∀ {S : Type} {n : ℕ} {T : Type} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))), Port.Orth (Port.sub a Port.fst) (Port.sub a (Port.sub Port.snd (Port.sub Port.snd Port.fst))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q16 := ProdObj (HFin n) q13
      let q20 := fixed (Fin 12)
      let q26 := HFin (n * n)
      let q29 := Arr q20 q26
      let q32 := ProdObj T q29
      let q35 := ProdObj q13 q32
      let q43 := HP S (Cabin n T)
      have q103 := fun (q52 : ShelfModel.Stage) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q52) (@Transfer.tr_std q52 Type Bool) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q52) (@Transfer.tr_std q52 Type (Fin 12)) :); have q101 := (fun (q53 : ShelfModel.Sample → Type)
        (q54 : Rep q52 S q53) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q99 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q52 n q55) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q55 (@Transfer.Prog.models_empty q52) q56 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q55 i)) (@Transfer.Prog.models_empty q52) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q62 (@Transfer.tr_std q52 Type Bool) :);
        have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q55 i) × Bool) (@Transfer.Prog.models_empty q52) q64 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q55 i * q55 i) (@Transfer.Prog.models_empty q52) (@Transfer.Prog.rep_read q52 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q52 _ _ _ _ n _ q55 q60 q56)) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin
        (q55 i * q55 i)) q68 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q97 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q52 T q57) => have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q57 (@Transfer.Prog.models_empty q52) q58 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q55 i * q55 i)) q67 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q57 i × (Fin 12 → Fin (q55 i * q55 i))) q66 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q57 i × (Fin 12 → Fin (q55 i * q55 i))) q65 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q55 i) × Bool) × Bool × q57 i × (Fin 12 → Fin (q55 i * q55 i))) q59 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q79 :); have q96 := (fun (q81 : Reidx q52) (q82 : (i : ShelfModel.Sample) → Port (q53 (q81.run i)) ((Fin (q55 (q81.run i)) × Bool) × Bool × q57 (q81.run i) × (Fin 12 → Fin (q55 (q81.run i) * q55 (q81.run i)))))
        (q83 : Rep q81.stage a q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q53 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q54 q81) :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q55 (q81.run i)) q84 (Rep.reidx q56 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q57 (q81.run i)) q85 (Rep.reidx q58 q81) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q82 q86 q83 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q55 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q56 q81) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (HFin n) _ (fun i => Fin (q55 (q81.run i))) (@Transfer.Prog.models_empty q81.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q90 (@Transfer.tr_std q81.stage Type Bool) :);
        have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q55 (q81.run i)) × Bool) q84 q92 :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q93 :); have q95 := (@Transfer.Prog.fits q81.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 (Fin ρ.1.1.2 × Bool)) (fun ρ => Port.sub ρ.2 Port.fst) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ =>
        Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q16) (fun i => ⟨⟨⟨⟨PUnit.unit, q53 (q81.run i)⟩, q55 (q81.run i)⟩, q57 (q81.run i)⟩, q82 i⟩) q87 q94 :);
        (Transfer.doneBase q81.stage _ q95 :) :); (Transfer.discharge _ _ q43 _ _ q80 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q52 Type ℕ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q101 :)
      have q152 := fun (q106 : ShelfModel.Stage) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 Type Bool) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 Type (Fin 12)) :); have q150 := (fun (q107 : ShelfModel.Sample → Type)
        (q108 : Rep q106 S q107) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q107 (@Transfer.Prog.models_empty q106) q108 :); have q148 := (fun (q109 : ShelfModel.Sample → ℕ) (q110 : Rep q106 n q109) =>
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q109 (@Transfer.Prog.models_empty q106) q110 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q109 i)) (@Transfer.Prog.models_empty q106) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q116
        (@Transfer.tr_std q106 Type Bool) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q109 i) × Bool)
        (@Transfer.Prog.models_empty q106) q118 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q109 i * q109 i) (@Transfer.Prog.models_empty q106) (@Transfer.Prog.rep_read q106 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q106 _ _ _ _ n _ q109 q114 q110)) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q109 i * q109 i)) q122 q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q125 :); have q146 := (fun (q111 : ShelfModel.Sample → Type) (q112 : Rep q106 T q111) =>
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q111 (@Transfer.Prog.models_empty q106) q112 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin
        (q109 i * q109 i)) q121 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q111 i × (Fin 12 → Fin
        (q109 i * q109 i))) q120 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q111 i × (Fin 12 → Fin
        (q109 i * q109 i))) q119 q130 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
        (q109 i) × Bool) × Bool × q111 i × (Fin 12 → Fin (q109 i * q109 i))) q113 q132 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q133 :); have q145 := (fun (q135 : Reidx q106)
        (q136 : (i : ShelfModel.Sample) → Port (q107 (q135.run i)) ((Fin (q109 (q135.run i)) × Bool) × Bool × q111 (q135.run i) × (Fin 12 → Fin (q109 (q135.run i) * q109 (q135.run i))))) (q137 : Rep q135.stage a q136) =>
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q107 (q135.run i)) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx q108 q135) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q109 (q135.run i)) q138 (Rep.reidx q110 q135) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q111 (q135.run i)) q139 (Rep.reidx q112 q135) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q136 q140 q137 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _
        (fun i => q111 (q135.run i)) q138 (Rep.reidx q112 q135) :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q142 :); have q144 := (@Transfer.Prog.fits q135.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd
        (Port.sub Port.snd Port.fst))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S T) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q107 (q135.run i)⟩, q109 (q135.run i)⟩, q111 (q135.run i)⟩, q136 i⟩) q141 q143 :); (Transfer.doneBase q135.stage _ q144 :) :); (Transfer.discharge _ _ q43 _ _ q134 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q106 (Type 1) Type) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type ℕ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q150 :)
      have q167 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q165 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q163 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5 i) × Bool) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 q10 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 i * q5 i)
        (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q5 i * q5 i)) q21 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q161 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7
        (@Transfer.Prog.models_empty q1) q8 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q19 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q18 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q17 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q38 :); have q160 := (fun (q40 : Reidx q1) (q41 : (i : ShelfModel.Sample) → Port (q2 (q40.run i)) ((Fin (q5 (q40.run i)) × Bool) × Bool × q7 (q40.run i) × (Fin 12 → Fin (q5 (q40.run i) * q5 (q40.run i)))))
        (q42 : Rep q40.stage a q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q3 q40) :); have q45 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q6 q40) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 (q40.run i))) (@Transfer.Prog.models_empty q40.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q47
        (@Transfer.tr_std q40.stage Type Bool) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5
        (q40.run i)) × Bool) q44 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7 (q40.run i)) q50 (Rep.reidx q8 q40) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _
        (@Transfer.Prog.models_push _ _ _ q43 _ a _ q41 (@Transfer.Prog.models_push _ _ _ q4 _ T _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q44 (Rep.reidx q6 q40)) (Rep.reidx q8 q40)) q42) :);
        have q105 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q16) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q16) T) (mix a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Fin (q5 (q40.run i)) × Bool⟩, q7
        (q40.run i)⟩) (fun i => Port.sub (q41 i) Port.fst) q51 q104 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q152) _ (@Transfer.Prog.models_push _ _ _ q43 _ a _ q41
        (@Transfer.Prog.models_push _ _ _ q4 _ T _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q44 (Rep.reidx q6 q40)) (Rep.reidx q8 q40)) q42) :); have q154 := (@Transfer.Prog.models_push q40.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S T) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q16)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q16) T) (mix a))
        (tank a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Fin (q5 (q40.run i)) × Bool⟩, q7 (q40.run i)⟩, Port.sub (q41 i) Port.fst⟩) (fun i => Port.sub (q41 i) (Port.sub Port.snd (Port.sub Port.snd Port.fst))) q105 q153 :);
        have q155 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q154 :); have q158 := (fun (q156 : ShelfModel.Sample) => @q0 (q2 (q40.run q156)) (q5 (q40.run q156)) (q7 (q40.run q156)) (q41 q156) :);
        have q159 := (Transfer.finish (hpOrth (mix a) (tank a)) _ q155 q158 :); (Transfer.doneBase q40.stage _ q159 :) :); (Transfer.discharge _ _ q43 _ _ q39 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q165 :)
      exact Transfer.doneClose _ _ q167); clear S T n a orth_mix_tank; intro S n T a)
  exact (Port.fst_orth_snd.sub_right _).inside _

lemma orth_probe_tank : hpOrth a.probe a.tank := by
  (suffices q0 : ∀ {S T : Type} {n : ℕ} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))), Port.Orth (Port.sub a (Port.sub Port.snd Port.fst)) (Port.sub a (Port.sub Port.snd (Port.sub Port.snd Port.fst))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q16 := ProdObj (HFin n) q13
      let q20 := fixed (Fin 12)
      let q26 := HFin (n * n)
      let q29 := Arr q20 q26
      let q32 := ProdObj T q29
      let q35 := ProdObj q13 q32
      let q43 := HP S (Cabin n T)
      have q93 := fun (q47 : ShelfModel.Stage) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q47) (@Transfer.tr_std q47 Type Bool) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q47) (@Transfer.tr_std q47 Type (Fin 12)) :); have q91 := (fun (q48 : ShelfModel.Sample → Type)
        (q49 : Rep q47 S q48) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q48 (@Transfer.Prog.models_empty q47) q49 :); have q89 := (fun (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q47 n q50) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q50 (@Transfer.Prog.models_empty q47) q51 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q50 i)) (@Transfer.Prog.models_empty q47) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q57 (@Transfer.tr_std q47 Type Bool) :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q50 i) × Bool) (@Transfer.Prog.models_empty q47) q59 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q50 i * q50 i) (@Transfer.Prog.models_empty q47) (@Transfer.Prog.rep_read q47 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q47 _ _ _ _ n _ q50 q55 q51)) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin
        (q50 i * q50 i)) q63 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q87 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q47 T q52) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q52 (@Transfer.Prog.models_empty q47) q53 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q50 i * q50 i)) q62 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q52 i × (Fin 12 → Fin (q50 i * q50 i))) q61 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q52 i × (Fin 12 → Fin (q50 i * q50 i))) q60 q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q50 i) × Bool) × Bool × q52 i × (Fin 12 → Fin (q50 i * q50 i))) q54 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q74 :); have q86 := (fun (q76 : Reidx q47) (q77 : (i : ShelfModel.Sample) → Port (q48 (q76.run i)) ((Fin (q50 (q76.run i)) × Bool) × Bool × q52 (q76.run i) × (Fin 12 → Fin (q50 (q76.run i) * q50 (q76.run i)))))
        (q78 : Rep q76.stage a q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q48 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q49 q76) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q50 (q76.run i)) q79 (Rep.reidx q51 q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q52 (q76.run i)) q80 (Rep.reidx q53 q76) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q77 q81 q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _
        (fun i => Bool) q79 (@Transfer.tr_std q76.stage Type Bool) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q83 :); have q85 := (@Transfer.Prog.fits q76.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 Bool) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd Port.fst))
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
        Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q13) (fun i => ⟨⟨⟨⟨PUnit.unit, q48 (q76.run i)⟩, q50
        (q76.run i)⟩, q52 (q76.run i)⟩, q77 i⟩) q82 q84 :); (Transfer.doneBase q76.stage _ q85 :) :); (Transfer.discharge _ _ q43 _ _ q75 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q87 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q91 :)
      have q145 := fun (q99 : ShelfModel.Stage) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q99) (@Transfer.tr_std q99 Type Bool) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q99) (@Transfer.tr_std q99 Type (Fin 12)) :); have q143 := (fun (q100 : ShelfModel.Sample → Type)
        (q101 : Rep q99 S q100) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q100 (@Transfer.Prog.models_empty q99) q101 :); have q141 := (fun (q102 : ShelfModel.Sample → ℕ) (q103 : Rep q99 n q102) =>
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q102 (@Transfer.Prog.models_empty q99) q103 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q102 i)) (@Transfer.Prog.models_empty q99) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q109
        (@Transfer.tr_std q99 Type Bool) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q102 i) × Bool)
        (@Transfer.Prog.models_empty q99) q111 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q102 i * q102 i) (@Transfer.Prog.models_empty q99) (@Transfer.Prog.rep_read q99 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q99 _ _ _ _ n _ q102 q107 q103)) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q26 _ (fun i => Fin (q102 i * q102 i)) q115 q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q118 :); have q139 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q99 T q104) =>
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q104 (@Transfer.Prog.models_empty q99) q105 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin
        (q102 i * q102 i)) q114 q119 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q104 i × (Fin 12 → Fin
        (q102 i * q102 i))) q113 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q104 i × (Fin 12 → Fin
        (q102 i * q102 i))) q112 q123 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
        (q102 i) × Bool) × Bool × q104 i × (Fin 12 → Fin (q102 i * q102 i))) q106 q125 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q126 :); have q138 := (fun (q128 : Reidx q99)
        (q129 : (i : ShelfModel.Sample) → Port (q100 (q128.run i)) ((Fin (q102 (q128.run i)) × Bool) × Bool × q104 (q128.run i) × (Fin 12 → Fin (q102 (q128.run i) * q102 (q128.run i))))) (q130 : Rep q128.stage a q129) =>
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q100 (q128.run i)) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx q101 q128) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q102 (q128.run i)) q131 (Rep.reidx q103 q128) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q104 (q128.run i)) q132 (Rep.reidx q105 q128) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q129 q133 q130 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _
        (fun i => q104 (q128.run i)) q131 (Rep.reidx q105 q128) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q135 :); have q137 := (@Transfer.Prog.fits q128.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd
        (Port.sub Port.snd Port.fst))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S T) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q100 (q128.run i)⟩, q102 (q128.run i)⟩, q104 (q128.run i)⟩, q129 i⟩) q134 q136 :); (Transfer.doneBase q128.stage _ q137 :) :); (Transfer.discharge _ _ q43 _ _ q127 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q99 (Type 1) Type) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 (Type 1) Type) q143 :)
      have q160 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q158 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q156 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 T q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q154 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7
        (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q7 i) × Bool) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q7 q10 q8 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q7 i * q7 i)
        (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q7 i * q7 i)) q21 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q7 i * q7 i)) q19 q28 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q5 i × (Fin 12 → Fin (q7 i * q7 i))) q18 q31 :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q5 i × (Fin 12 → Fin (q7 i * q7 i))) q17 q34 :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q7 i) × Bool) × Bool × q5 i × (Fin 12 → Fin
        (q7 i * q7 i))) q9 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q38 :); have q153 := (fun (q40 : Reidx q1) (q41 : (i : ShelfModel.Sample) → Port (q2 (q40.run i)) ((Fin (q7
        (q40.run i)) × Bool) × Bool × q5 (q40.run i) × (Fin 12 → Fin (q7 (q40.run i) * q7 (q40.run i))))) (q42 : Rep q40.stage a q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q40.run i))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q3 q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q44 (@Transfer.tr_std q40.stage Type Bool) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q5 (q40.run i)) q45 (Rep.reidx q6 q40) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q40.run i)) q44
        (Rep.reidx q8 q40) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q5 (q40.run i)) q94 (Rep.reidx q6 q40) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q41 q95 q42 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q96 :); have q98 := (@Transfer.Prog.models_push q40.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q13) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q13) T) (probe a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Bool⟩, q5 (q40.run i)⟩) (fun i => Port.sub (q41 i) (Port.sub Port.snd Port.fst)) q46 q97 :);
        have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q145) _ q96 :); have q147 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ =>
        Port ρ.1.1.1.2 ρ.1.2) (HP S T) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q13) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q13) T) (probe a)) (tank a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Bool⟩, q5
        (q40.run i)⟩, Port.sub (q41 i) (Port.sub Port.snd Port.fst)⟩) (fun i => Port.sub (q41 i) (Port.sub Port.snd (Port.sub Port.snd Port.fst))) q98 q146 :); have q148 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Port.Orth ρ.1.2 ρ.2) _ _ q147 :); have q151 := (fun (q149 : ShelfModel.Sample) => @q0 (q2 (q40.run q149)) (q5 (q40.run q149)) (q7 (q40.run q149)) (q41 q149) :); have q152 := (Transfer.finish (hpOrth (probe a)
        (tank a)) _ q148 q151 :); (Transfer.doneBase q40.stage _ q152 :) :); (Transfer.discharge _ _ q43 _ _ q39 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q158 :)
      exact Transfer.doneClose _ _ q160); clear S T n a orth_probe_tank; intro S T n a)
  exact ((Port.fst_orth_snd.sub_right _).inside _).inside _

lemma orth_mix_spare : hpOrth a.mix (a.spare i) := by
  (suffices q0 : ∀ {S : Type} {n : ℕ} {T : Type} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))) (i : Fin 12), Port.Orth (Port.sub a Port.fst) (Port.sub a (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd
     (Port.coord (fun a => Fin (n * n)) i))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q16 := ProdObj (HFin n) q13
      let q20 := fixed (Fin 12)
      let q26 := HFin (n * n)
      let q29 := Arr q20 q26
      let q32 := ProdObj T q29
      let q35 := ProdObj q13 q32
      let q43 := HP S (Cabin n T)
      have q107 := fun (q56 : ShelfModel.Stage) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q56) (@Transfer.tr_std q56 Type Bool) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q56) (@Transfer.tr_std q56 Type (Fin 12)) :); have q105 := (fun (q57 : ShelfModel.Sample → Type)
        (q58 : Rep q56 S q57) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q103 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q56 n q59) =>
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q59 (@Transfer.Prog.models_empty q56) q60 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q59 i)) (@Transfer.Prog.models_empty q56) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q66 (@Transfer.tr_std q56 Type Bool) :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q59 i) × Bool) (@Transfer.Prog.models_empty q56) q68 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q59 i * q59 i) (@Transfer.Prog.models_empty q56) (@Transfer.Prog.rep_read q56 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q56 _ _ _ _ n _ q59 q64 q60)) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin
        (q59 i * q59 i)) q72 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q101 := (fun (q61 : ShelfModel.Sample → Type) (q62 : Rep q56 T q61) => have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q61 (@Transfer.Prog.models_empty q56) q62 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q59 i * q59 i)) q71 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q61 i × (Fin 12 → Fin (q59 i * q59 i))) q70 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q61 i × (Fin 12 → Fin (q59 i * q59 i))) q69 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q59 i) × Bool) × Bool × q61 i × (Fin 12 → Fin (q59 i * q59 i))) q63 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q83 :); have q100 := (fun (q85 : Reidx q56) (q86 : (i : ShelfModel.Sample) → Port (q57 (q85.run i)) ((Fin (q59 (q85.run i)) × Bool) × Bool × q61 (q85.run i) × (Fin 12 → Fin (q59 (q85.run i) * q59 (q85.run i)))))
        (q87 : Rep q85.stage a q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q57 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q58 q85) :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q59 (q85.run i)) q88 (Rep.reidx q60 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q61 (q85.run i)) q89 (Rep.reidx q62 q85) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q86 q90 q87 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q59 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q60 q85) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (HFin n) _ (fun i => Fin (q59 (q85.run i))) (@Transfer.Prog.models_empty q85.stage) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q94 (@Transfer.tr_std q85.stage Type Bool) :);
        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q59 (q85.run i)) × Bool) q88 q96 :);
        have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q85.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 (Fin ρ.1.1.2 × Bool)) (fun ρ => Port.sub ρ.2 Port.fst) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ =>
        Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q16) (fun i => ⟨⟨⟨⟨PUnit.unit, q57 (q85.run i)⟩, q59 (q85.run i)⟩, q61 (q85.run i)⟩, q86 i⟩) q91 q98 :);
        (Transfer.doneBase q85.stage _ q99 :) :); (Transfer.discharge _ _ q43 _ _ q84 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q56 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q105 :)
      have q163 := fun (q110 : ShelfModel.Stage) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q110) (@Transfer.tr_std q110 Type Bool) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q110) (@Transfer.tr_std q110 Type (Fin 12)) :); have q161 := (fun (q111 : ShelfModel.Sample → Type)
        (q112 : Rep q110 S q111) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q111 (@Transfer.Prog.models_empty q110) q112 :); have q159 := (fun (q113 : ShelfModel.Sample → ℕ) (q114 : Rep q110 n q113) =>
        have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q113 (@Transfer.Prog.models_empty q110) q114 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q113 i)) (@Transfer.Prog.models_empty q110) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q120
        (@Transfer.tr_std q110 Type Bool) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q113 i) × Bool)
        (@Transfer.Prog.models_empty q110) q122 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q113 i * q113 i) (@Transfer.Prog.models_empty q110) (@Transfer.Prog.rep_read q110 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q110 _ _ _ _ n _ q113 q118 q114)) :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q113 i * q113 i)) q126 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q129 :); have q157 := (fun (q115 : ShelfModel.Sample → Type) (q116 : Rep q110 T q115) =>
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q115 (@Transfer.Prog.models_empty q110) q116 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin
        (q113 i * q113 i)) q125 q130 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q115 i × (Fin 12 → Fin
        (q113 i * q113 i))) q124 q132 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q115 i × (Fin 12 → Fin
        (q113 i * q113 i))) q123 q134 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
        (q113 i) × Bool) × Bool × q115 i × (Fin 12 → Fin (q113 i * q113 i))) q117 q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q137 :); have q156 := (fun (q139 : Reidx q110)
        (q140 : (i : ShelfModel.Sample) → Port (q111 (q139.run i)) ((Fin (q113 (q139.run i)) × Bool) × Bool × q115 (q139.run i) × (Fin 12 → Fin (q113 (q139.run i) * q113 (q139.run i))))) (q141 : Rep q139.stage a q140) =>
        have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q111 (q139.run i)) (@Transfer.Prog.models_empty q139.stage) (Rep.reidx q112 q139) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q113 (q139.run i)) q144 (Rep.reidx q114 q139) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q115 (q139.run i)) q145 (Rep.reidx q116 q139) :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q140 q146 q141 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (n * n) _ (fun i => q113 (q139.run i) * q113 (q139.run i)) (@Transfer.Prog.models_empty q139.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q139.stage) (Rep.reidx q114 q139)) (Rep.reidx q114 q139))) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q149 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q113 (q139.run i) * q113 (q139.run i))) q144 q150 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q151 :);
        have q154 := (fun (q142 : ShelfModel.Sample → Fin 12) (q143 : Rep q139.stage i q142) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q20 _ i _ q142 q147 q143 :); have q153 := (@Transfer.Prog.fits q139.stage
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) × Fin 12) (fun ρ => Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2 * ρ.1.1.1.2))) (fun ρ =>
        Port.sub ρ.1.2 (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (ρ.1.1.1.2 * ρ.1.1.1.2)) ρ.2))))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Fin 12) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
        (ρ.1.2 * ρ.1.2)))) q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) n) T) a) i) (HP S q26) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q111 (q139.run i)⟩, q113 (q139.run i)⟩, q115 (q139.run i)⟩, q140 i⟩, q142 i⟩) q148 q152 :); (Transfer.doneBase q139.stage _ q153 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139.stage Type (Fin 12)) q154 :) :); (Transfer.discharge _ _ q43 _ _ q138 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 (Type 1) Type) q157 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 Type ℕ) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 (Type 1) Type) q161 :)
      have q184 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q182 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q180 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5 i) × Bool) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 q10 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 i * q5 i)
        (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q5 i * q5 i)) q21 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q178 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7
        (@Transfer.Prog.models_empty q1) q8 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q19 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q18 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q17 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q38 :); have q177 := (fun (q40 : Reidx q1) (q41 : (i : ShelfModel.Sample) → Port (q2 (q40.run i)) ((Fin (q5 (q40.run i)) × Bool) × Bool × q7 (q40.run i) × (Fin 12 → Fin (q5 (q40.run i) * q5 (q40.run i)))))
        (q42 : Rep q40.stage a q41) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q3 q40) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q6 q40) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 (q40.run i))) (@Transfer.Prog.models_empty q40.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q49
        (@Transfer.tr_std q40.stage Type Bool) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5
        (q40.run i)) × Bool) q46 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q5 (q40.run i) * q5 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q47 (Rep.reidx q6 q40))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q5 (q40.run i) * q5 (q40.run i))) q52 q54 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ (@Transfer.Prog.models_push _ _ _ q43 _ a _ q41
        (@Transfer.Prog.models_push _ _ _ q4 _ T _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q46 (Rep.reidx q6 q40)) (@Rep.reidx q1 q4 _ T q7 q8 q40)) q42) :); have q109 := (@Transfer.Prog.models_push q40.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q16) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q16) q26) (mix a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Fin (q5 (q40.run i)) × Bool⟩, Fin (q5 (q40.run i) * q5 (q40.run i))⟩) (fun i => Port.sub
        (q41 i) Port.fst) q55 q108 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q40.run i)) q46 (Rep.reidx q6 q40) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i =>
        q7 (q40.run i)) q164 (Rep.reidx q8 q40) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q43 _ a _ q41 q165 q42 :); have q175 := (fun
        (q44 : ShelfModel.Sample → Fin 12) (q45 : Rep q40.stage i q44) => have q167 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q20 _ i _ q44 q166 q45 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q163) _ q167 :); have q169 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S q26) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q16) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q16) q26) (mix a)) (spare a i) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q40.run i)⟩, Fin (q5 (q40.run i)) × Bool⟩, Fin (q5 (q40.run i) * q5 (q40.run i))⟩, Port.sub
        (q41 i) Port.fst⟩) (fun i => Port.sub (q41 i) (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (q5 (q40.run i) * q5 (q40.run i))) (q44 i)))))) q109 q168 :); have q170 := (Transfer.Prog.tr_readProp _
        (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q169 :); have q173 := (fun (q171 : ShelfModel.Sample) => @q0 (q2 (q40.run q171)) (q5 (q40.run q171)) (q7 (q40.run q171)) (q41 q171) (q44 q171) :); have q174 := (Transfer.finish (hpOrth (mix a)
        (spare a i)) _ q170 q173 :); (Transfer.doneBase q40.stage _ q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage Type (Fin 12)) q175 :) :); (Transfer.discharge _ _ q43 _ _ q39 q177 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q180 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q182 :)
      exact Transfer.doneClose _ _ q184); clear S T n a i orth_mix_spare; intro S n T a i)
  exact (Port.fst_orth_snd.sub_right _).inside _

lemma orth_probe_spare : hpOrth a.probe (a.spare i) := by
  (suffices q0 : ∀ {S : Type} {n : ℕ} {T : Type} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))) (i : Fin 12), Port.Orth (Port.sub a (Port.sub Port.snd Port.fst)) (Port.sub a (Port.sub Port.snd (Port.sub Port.snd
     (Port.sub Port.snd (Port.coord (fun a => Fin (n * n)) i))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q16 := ProdObj (HFin n) q13
      let q20 := fixed (Fin 12)
      let q24 := n * n
      let q27 := HFin q24
      let q30 := Arr q20 q27
      let q33 := ProdObj T q30
      let q36 := ProdObj q13 q33
      let q44 := HP S (Cabin n T)
      have q101 := fun (q55 : ShelfModel.Stage) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q55) (@Transfer.tr_std q55 Type Bool) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q55) (@Transfer.tr_std q55 Type (Fin 12)) :); have q99 := (fun (q56 : ShelfModel.Sample → Type)
        (q57 : Rep q55 S q56) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q56 (@Transfer.Prog.models_empty q55) q57 :); have q97 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q55 n q58) =>
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q58 (@Transfer.Prog.models_empty q55) q59 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q58 i)) (@Transfer.Prog.models_empty q55) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q65 (@Transfer.tr_std q55 Type Bool) :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q58 i) × Bool) (@Transfer.Prog.models_empty q55) q67 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q58 i * q58 i) (@Transfer.Prog.models_empty q55) (@Transfer.Prog.rep_read q55 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q55 _ _ _ _ n _ q58 q63 q59)) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin
        (q58 i * q58 i)) q71 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q95 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q55 T q60) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q60 (@Transfer.Prog.models_empty q55) q61 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin 12 → Fin (q58 i * q58 i)) q70 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => q60 i × (Fin 12 → Fin (q58 i * q58 i))) q69 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Bool × q60 i × (Fin 12 → Fin (q58 i * q58 i))) q68 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q58 i) × Bool) × Bool × q60 i × (Fin 12 → Fin (q58 i * q58 i))) q62 q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q82 :); have q94 := (fun (q84 : Reidx q55) (q85 : (i : ShelfModel.Sample) → Port (q56 (q84.run i)) ((Fin (q58 (q84.run i)) × Bool) × Bool × q60 (q84.run i) × (Fin 12 → Fin (q58 (q84.run i) * q58 (q84.run i)))))
        (q86 : Rep q84.stage a q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q56 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q57 q84) :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q58 (q84.run i)) q87 (Rep.reidx q59 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q60 (q84.run i)) q88 (Rep.reidx q61 q84) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 _ a _ q85 q89 q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _
        (fun i => Bool) q87 (@Transfer.tr_std q84.stage Type Bool) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q84.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 Bool) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd Port.fst))
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
        Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S q13) (fun i => ⟨⟨⟨⟨PUnit.unit, q56 (q84.run i)⟩, q58
        (q84.run i)⟩, q60 (q84.run i)⟩, q85 i⟩) q90 q92 :); (Transfer.doneBase q84.stage _ q93 :) :); (Transfer.discharge _ _ q44 _ _ q83 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type ℕ) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q99 :)
      have q157 := fun (q104 : ShelfModel.Stage) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q104) (@Transfer.tr_std q104 Type Bool) :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q104) (@Transfer.tr_std q104 Type (Fin 12)) :); have q155 := (fun (q105 : ShelfModel.Sample → Type)
        (q106 : Rep q104 S q105) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q105 (@Transfer.Prog.models_empty q104) q106 :); have q153 := (fun (q107 : ShelfModel.Sample → ℕ) (q108 : Rep q104 n q107) =>
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q107 (@Transfer.Prog.models_empty q104) q108 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q107 i)) (@Transfer.Prog.models_empty q104) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q114
        (@Transfer.tr_std q104 Type Bool) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q107 i) × Bool)
        (@Transfer.Prog.models_empty q104) q116 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q107 i * q107 i) (@Transfer.Prog.models_empty q104) (@Transfer.Prog.rep_read q104 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q104 _ _ _ _ n _ q107 q112 q108)) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q107 i * q107 i)) q120 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q151 := (fun (q109 : ShelfModel.Sample → Type) (q110 : Rep q104 T q109) =>
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q109 (@Transfer.Prog.models_empty q104) q110 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin 12 → Fin
        (q107 i * q107 i)) q119 q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => q109 i × (Fin 12 → Fin
        (q107 i * q107 i))) q118 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Bool × q109 i × (Fin 12 → Fin
        (q107 i * q107 i))) q117 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
        (q107 i) × Bool) × Bool × q109 i × (Fin 12 → Fin (q107 i * q107 i))) q111 q130 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q131 :); have q150 := (fun (q133 : Reidx q104)
        (q134 : (i : ShelfModel.Sample) → Port (q105 (q133.run i)) ((Fin (q107 (q133.run i)) × Bool) × Bool × q109 (q133.run i) × (Fin 12 → Fin (q107 (q133.run i) * q107 (q133.run i))))) (q135 : Rep q133.stage a q134) =>
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q105 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q106 q133) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q107 (q133.run i)) q138 (Rep.reidx q108 q133) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q109 (q133.run i)) q139 (Rep.reidx q110 q133) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 _ a _ q134 q140 q135 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q24 _ (fun i => q107 (q133.run i) * q107 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q108 q133)) (Rep.reidx q108 q133))) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q143 :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q107 (q133.run i) * q107 (q133.run i))) q138 q144 :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q145 :);
        have q148 := (fun (q136 : ShelfModel.Sample → Fin 12) (q137 : Rep q133.stage i q136) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q20 _ i _ q136 q141 q137 :); have q147 := (@Transfer.Prog.fits q133.stage
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) × Fin 12) (fun ρ => Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2 * ρ.1.1.1.2))) (fun ρ =>
        Port.sub ρ.1.2 (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (ρ.1.1.1.2 * ρ.1.1.1.2)) ρ.2))))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Fin 12) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
        (ρ.1.2 * ρ.1.2)))) q44 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) n) T) a) i) (HP S q27) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q105 (q133.run i)⟩, q107 (q133.run i)⟩, q109 (q133.run i)⟩, q134 i⟩, q136 i⟩) q142 q146 :); (Transfer.doneBase q133.stage _ q147 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133.stage Type (Fin 12)) q148 :) :); (Transfer.discharge _ _ q44 _ _ q132 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 (Type 1) Type) q151 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 Type ℕ) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 (Type 1) Type) q155 :)
      have q178 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q176 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q174 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q5 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q5 i) × Bool) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q5 q10 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q5 i * q5 i)
        (@Transfer.Prog.models_empty q1) q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q5 i * q5 i)) q21 q26 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q172 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 T q7) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q7
        (@Transfer.Prog.models_empty q1) q8 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin 12 → Fin (q5 i * q5 i)) q19 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => q7 i × (Fin 12 → Fin (q5 i * q5 i))) q18 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q17 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q5 i) × Bool) × Bool × q7 i × (Fin 12 → Fin (q5 i * q5 i))) q9 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q39 :); have q171 := (fun (q41 : Reidx q1) (q42 : (i : ShelfModel.Sample) → Port (q2 (q41.run i)) ((Fin (q5 (q41.run i)) × Bool) × Bool × q7 (q41.run i) × (Fin 12 → Fin (q5 (q41.run i) * q5 (q41.run i)))))
        (q43 : Rep q41.stage a q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q6 q41) :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q41.run i)) q47 (Rep.reidx q6 q41) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q24 _ (fun i => q5 (q41.run i) * q5 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q3 q41) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q52
        (@Transfer.tr_std q41.stage Type Bool) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q5 (q41.run i) * q5 (q41.run i))) q53 q51 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q101) _ (@Transfer.Prog.models_push _ _ _ q44 _ a _ q42 (@Transfer.Prog.models_push _ _ _ q4 _ T _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q52 (Rep.reidx q6 q41))
        (@Rep.reidx q1 q4 _ T q7 q8 q41)) q43) :); have q103 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q13) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q13) q27) (probe a) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q41.run i)⟩, Bool⟩, Fin (q5 (q41.run i) * q5 (q41.run i))⟩) (fun i => Port.sub (q42 i) (Port.sub Port.snd Port.fst)) q54 q102 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5
        (q41.run i)) q52 (Rep.reidx q6 q41) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q7 (q41.run i)) q158 (Rep.reidx q8 q41) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 _ a _ q42 q159 q43 :); have q169 := (fun (q45 : ShelfModel.Sample → Fin 12) (q46 : Rep q41.stage i q45) => have q161 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin 12) q20 _ i _ q45 q160 q46 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q157) _ q161 :); have q163 := (@Transfer.Prog.models_push q41.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S q27) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q13)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q13) q27)
        (probe a)) (spare a i) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q41.run i)⟩, Bool⟩, Fin (q5 (q41.run i) * q5 (q41.run i))⟩, Port.sub (q42 i) (Port.sub Port.snd Port.fst)⟩) (fun i => Port.sub (q42 i) (Port.sub Port.snd (Port.sub Port.snd
        (Port.sub Port.snd (Port.coord (fun a => Fin (q5 (q41.run i) * q5 (q41.run i))) (q45 i)))))) q103 q162 :); have q164 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q163 :); have q167 := (fun
        (q165 : ShelfModel.Sample) => @q0 (q2 (q41.run q165)) (q5 (q41.run q165)) (q7 (q41.run q165)) (q42 q165) (q45 q165) :); have q168 := (Transfer.finish (hpOrth (probe a) (spare a i)) _ q164 q167 :);
        (Transfer.doneBase q41.stage _ q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type (Fin 12)) q169 :) :); (Transfer.discharge _ _ q44 _ _ q40 q171 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q176 :)
      exact Transfer.doneClose _ _ q178); clear S T n a i orth_probe_spare; intro S n T a i)
  exact ((Port.fst_orth_snd.sub_right _).inside _).inside _

lemma orth_tank_spare : hpOrth a.tank (a.spare i) := by
  (suffices q0 : ∀ {S T : Type} {n : ℕ} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))) (i : Fin 12), Port.Orth (Port.sub a (Port.sub Port.snd (Port.sub Port.snd Port.fst))) (Port.sub a (Port.sub Port.snd
     (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (n * n)) i))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q16 := ProdObj (HFin n) q13
      let q20 := fixed (Fin 12)
      let q24 := n * n
      let q27 := HFin q24
      let q30 := Arr q20 q27
      let q33 := ProdObj T q30
      let q36 := ProdObj q13 q33
      let q44 := HP S (Cabin n T)
      have q101 := fun (q55 : ShelfModel.Stage) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q55) (@Transfer.tr_std q55 Type Bool) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q55) (@Transfer.tr_std q55 Type (Fin 12)) :); have q99 := (fun (q56 : ShelfModel.Sample → Type)
        (q57 : Rep q55 S q56) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q56 (@Transfer.Prog.models_empty q55) q57 :); have q97 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q55 n q58) =>
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q58 (@Transfer.Prog.models_empty q55) q59 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q58 i)) (@Transfer.Prog.models_empty q55) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q65 (@Transfer.tr_std q55 Type Bool) :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q58 i) × Bool) (@Transfer.Prog.models_empty q55) q67 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q58 i * q58 i) (@Transfer.Prog.models_empty q55) (@Transfer.Prog.rep_read q55 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q55 _ _ _ _ n _ q58 q63 q59)) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin
        (q58 i * q58 i)) q71 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q95 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q55 T q60) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q60 (@Transfer.Prog.models_empty q55) q61 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin 12 → Fin (q58 i * q58 i)) q70 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => q60 i × (Fin 12 → Fin (q58 i * q58 i))) q69 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Bool × q60 i × (Fin 12 → Fin (q58 i * q58 i))) q68 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q58 i) × Bool) × Bool × q60 i × (Fin 12 → Fin (q58 i * q58 i))) q62 q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q82 :); have q94 := (fun (q84 : Reidx q55) (q85 : (i : ShelfModel.Sample) → Port (q56 (q84.run i)) ((Fin (q58 (q84.run i)) × Bool) × Bool × q60 (q84.run i) × (Fin 12 → Fin (q58 (q84.run i) * q58 (q84.run i)))))
        (q86 : Rep q84.stage a q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q56 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q57 q84) :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q58 (q84.run i)) q87 (Rep.reidx q59 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q60 (q84.run i)) q88 (Rep.reidx q61 q84) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 _ a _ q85 q89 q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _
        (fun i => q60 (q84.run i)) q87 (Rep.reidx q61 q84) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q84.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.sub ρ.2 (Port.sub Port.snd
        (Port.sub Port.snd Port.fst))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) n) T) a) (HP S T) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q56 (q84.run i)⟩, q58 (q84.run i)⟩, q60 (q84.run i)⟩, q85 i⟩) q90 q92 :); (Transfer.doneBase q84.stage _ q93 :) :); (Transfer.discharge _ _ q44 _ _ q83 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q55 (Type 1) Type) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type ℕ) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q99 :)
      have q157 := fun (q104 : ShelfModel.Stage) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q104) (@Transfer.tr_std q104 Type Bool) :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q104) (@Transfer.tr_std q104 Type (Fin 12)) :); have q155 := (fun (q105 : ShelfModel.Sample → Type)
        (q106 : Rep q104 S q105) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q105 (@Transfer.Prog.models_empty q104) q106 :); have q153 := (fun (q107 : ShelfModel.Sample → ℕ) (q108 : Rep q104 n q107) =>
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q107 (@Transfer.Prog.models_empty q104) q108 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q107 i)) (@Transfer.Prog.models_empty q104) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q114
        (@Transfer.tr_std q104 Type Bool) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q107 i) × Bool)
        (@Transfer.Prog.models_empty q104) q116 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q107 i * q107 i) (@Transfer.Prog.models_empty q104) (@Transfer.Prog.rep_read q104 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q104 _ _ _ _ n _ q107 q112 q108)) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q107 i * q107 i)) q120 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q151 := (fun (q109 : ShelfModel.Sample → Type) (q110 : Rep q104 T q109) =>
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ q109 (@Transfer.Prog.models_empty q104) q110 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin 12 → Fin
        (q107 i * q107 i)) q119 q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => q109 i × (Fin 12 → Fin
        (q107 i * q107 i))) q118 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Bool × q109 i × (Fin 12 → Fin
        (q107 i * q107 i))) q117 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin
        (q107 i) × Bool) × Bool × q109 i × (Fin 12 → Fin (q107 i * q107 i))) q111 q130 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q131 :); have q150 := (fun (q133 : Reidx q104)
        (q134 : (i : ShelfModel.Sample) → Port (q105 (q133.run i)) ((Fin (q107 (q133.run i)) × Bool) × Bool × q109 (q133.run i) × (Fin 12 → Fin (q107 (q133.run i) * q107 (q133.run i))))) (q135 : Rep q133.stage a q134) =>
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q105 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q106 q133) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q107 (q133.run i)) q138 (Rep.reidx q108 q133) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q109 (q133.run i)) q139 (Rep.reidx q110 q133) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 _ a _ q134 q140 q135 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q24 _ (fun i => q107 (q133.run i) * q107 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q108 q133)) (Rep.reidx q108 q133))) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q143 :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q107 (q133.run i) * q107 (q133.run i))) q138 q144 :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q145 :);
        have q148 := (fun (q136 : ShelfModel.Sample → Fin 12) (q137 : Rep q133.stage i q136) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q20 _ i _ q136 q141 q137 :); have q147 := (@Transfer.Prog.fits q133.stage
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) × Fin 12) (fun ρ => Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2 * ρ.1.1.1.2))) (fun ρ =>
        Port.sub ρ.1.2 (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (ρ.1.1.1.2 * ρ.1.1.1.2)) ρ.2))))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Fin 12) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
        (ρ.1.2 * ρ.1.2)))) q44 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) n) T) a) i) (HP S q27) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q105 (q133.run i)⟩, q107 (q133.run i)⟩, q109 (q133.run i)⟩, q134 i⟩, q136 i⟩) q142 q146 :); (Transfer.doneBase q133.stage _ q147 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133.stage Type (Fin 12)) q148 :) :); (Transfer.discharge _ _ q44 _ _ q132 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 (Type 1) Type) q151 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 Type ℕ) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q104 (Type 1) Type) q155 :)
      have q178 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q176 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q174 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 T q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ T _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q172 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7
        (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (q7 i) × Bool) (@Transfer.Prog.models_empty q1) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q7 q10 q8 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q7 i * q7 i)
        (@Transfer.Prog.models_empty q1) q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q7 i * q7 i)) q21 q26 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin 12 → Fin (q7 i * q7 i)) q19 q29 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => q5 i × (Fin 12 → Fin (q7 i * q7 i))) q18 q32 :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Bool × q5 i × (Fin 12 → Fin (q7 i * q7 i))) q17 q35 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Cabin n T) _ (fun i => (Fin (q7 i) × Bool) × Bool × q5 i × (Fin 12 → Fin
        (q7 i * q7 i))) q9 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q39 :); have q171 := (fun (q41 : Reidx q1) (q42 : (i : ShelfModel.Sample) → Port (q2 (q41.run i)) ((Fin (q7
        (q41.run i)) × Bool) × Bool × q5 (q41.run i) × (Fin 12 → Fin (q7 (q41.run i) * q7 (q41.run i))))) (q43 : Rep q41.stage a q42) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q41.run i))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q8 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q41.run i)) q47 (Rep.reidx q8 q41) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => q7 (q41.run i) * q7 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) q49 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q3 q41) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q5 (q41.run i)) q52 (Rep.reidx q6 q41) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q27 _ (fun i => Fin (q7 (q41.run i) * q7
        (q41.run i))) q53 q51 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ (@Transfer.Prog.models_push _ _ _ q44 _ a _ q42 (@Transfer.Prog.models_push _ _ _ q4 _ T _ _
        (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q52 (Rep.reidx q8 q41)) (Rep.reidx q6 q41)) q43) :); have q103 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S T) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) T) q27)
        (tank a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q41.run i)⟩, q5 (q41.run i)⟩, Fin (q7 (q41.run i) * q7 (q41.run i))⟩) (fun i => Port.sub (q42 i) (Port.sub Port.snd (Port.sub Port.snd Port.fst))) q54 q102 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q41.run i)) q52 (Rep.reidx q8 q41) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ T _ (fun i => q5 (q41.run i)) q158
        (Rep.reidx q6 q41) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q44 _ a _ q42 q159 q43 :); have q169 := (fun
        (q45 : ShelfModel.Sample → Fin 12) (q46 : Rep q41.stage i q45) => have q161 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q20 _ i _ q45 q160 q46 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q157) _ q161 :); have q163 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S q27) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S T) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) T) q27) (tank a)) (spare a i) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q41.run i)⟩, q5 (q41.run i)⟩, Fin (q7 (q41.run i) * q7 (q41.run i))⟩, Port.sub (q42 i)
        (Port.sub Port.snd (Port.sub Port.snd Port.fst))⟩) (fun i => Port.sub (q42 i) (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (q7 (q41.run i) * q7 (q41.run i))) (q45 i)))))) q103 q162 :);
        have q164 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q163 :); have q167 := (fun (q165 : ShelfModel.Sample) => @q0 (q2 (q41.run q165)) (q5 (q41.run q165)) (q7 (q41.run q165)) (q42 q165) (q45 q165) :);
        have q168 := (Transfer.finish (hpOrth (tank a) (spare a i)) _ q164 q167 :); (Transfer.doneBase q41.stage _ q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type (Fin 12)) q169 :) :);
        (Transfer.discharge _ _ q44 _ _ q40 q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q174 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q176 :)
      exact Transfer.doneClose _ _ q178); clear S T n a i orth_tank_spare; intro S T n a i)
  exact (((Port.fst_orth_snd.sub_right _).inside _).inside _).inside _

variable {i}

lemma orth_spare {j : fixed (Fin 12)} (h : i ≠ j) : hpOrth (a.spare i) (a.spare j) := by
  (suffices q0 : ∀ {i j : Fin 12}, ¬i = j → ∀ {S : Type} {n : ℕ} {T : Type} (a : Port S ((Fin n × Bool) × Bool × T × (Fin 12 → Fin (n * n)))), Port.Orth (Port.sub a (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord
     (fun a => Fin (n * n)) i))))) (Port.sub a (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (n * n)) j))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed (Fin 12)
      let q13 := GermKit.U.standard Type
      let q22 := fixed Bool
      let q25 := ProdObj (HFin n) q22
      let q32 := n * n
      let q35 := HFin q32
      let q38 := Arr q4 q35
      let q41 := ProdObj T q38
      let q44 := ProdObj q22 q41
      let q52 := HP S (Cabin n T)
      let q104 := HP S q35
      have q115 := fun (q61 : ShelfModel.Stage) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool) (@Transfer.Prog.models_empty q61) (@Transfer.tr_std q61 Type Bool) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q4 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q61) (@Transfer.tr_std q61 Type (Fin 12)) :); have q113 := (fun (q62 : ShelfModel.Sample → Type)
        (q63 : Rep q61 S q62) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ S _ q62 (@Transfer.Prog.models_empty q61) q63 :); have q111 := (fun (q64 : ShelfModel.Sample → ℕ) (q65 : Rep q61 n q64) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q64 (@Transfer.Prog.models_empty q61) q65 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q64 i)) (@Transfer.Prog.models_empty q61) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool) q71 (@Transfer.tr_std q61 Type Bool) :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q25 _ (fun i => Fin (q64 i) × Bool) (@Transfer.Prog.models_empty q61) q73 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q64 i * q64 i) (@Transfer.Prog.models_empty q61) (@Transfer.Prog.rep_read q61 _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _
        (@Transfer.Prog.models_push q61 _ _ _ _ n _ q64 q69 q65)) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Fin
        (q64 i * q64 i)) q77 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q109 := (fun (q66 : ShelfModel.Sample → Type) (q67 : Rep q61 T q66) => have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ T _ q66 (@Transfer.Prog.models_empty q61) q67 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q38 _ (fun i => Fin 12 → Fin (q64 i * q64 i)) q76 q81 :); have q83 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => q66 i × (Fin 12 → Fin (q64 i * q64 i))) q75 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q44 _ (fun i => Bool × q66 i × (Fin 12 → Fin (q64 i * q64 i))) q74 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Cabin n T) _ (fun i => (Fin (q64 i) × Bool) × Bool × q66 i × (Fin 12 → Fin (q64 i * q64 i))) q68 q87 :);
        have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q88 :); have q108 := (fun (q90 : Reidx q61) (q91 : (i : ShelfModel.Sample) → Port (q62 (q90.run i)) ((Fin (q64 (q90.run i)) × Bool) × Bool × q66
        (q90.run i) × (Fin 12 → Fin (q64 (q90.run i) * q64 (q90.run i))))) (q92 : Rep q90.stage a q91) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ S _ (fun i => q62 (q90.run i)) (@Transfer.Prog.models_empty q90.stage)
        (Rep.reidx q63 q90) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q64 (q90.run i)) q95 (Rep.reidx q65 q90) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ T _ (fun i => q66
        (q90.run i)) q96 (Rep.reidx q67 q90) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q52 _ a _ q91 q97 q92 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q64 (q90.run i) * q64 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q65 q90)) (Rep.reidx q65 q90))) :);
        have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Fin (q64 (q90.run i) * q64 (q90.run i))) q95 q101 :);
        have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q102 :); have q106 := (fun (q93 : ShelfModel.Sample → Fin 12) (q94 : Rep q90.stage i q93) => have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin 12) q4 _ i _ q93 q98 q94 :); have q105 := (@Transfer.Prog.fits q90.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) × Fin 12)
        (fun ρ => Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2 * ρ.1.1.1.2))) (fun ρ => Port.sub ρ.1.2 (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (ρ.1.1.1.2 * ρ.1.1.1.2)) ρ.2))))) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Fin 12) q4 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type)
        (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q52 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty S) n) T) a) i) q104 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q62 (q90.run i)⟩, q64 (q90.run i)⟩, q66 (q90.run i)⟩, q91 i⟩, q93 i⟩) q99 q103 :);
        (Transfer.doneBase q90.stage _ q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90.stage Type (Fin 12)) q106 :) :); (Transfer.discharge _ _ q52 _ _ q89 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q61 (Type 1) Type) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℕ) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q113 :)
      have q175 := fun (q122 : ShelfModel.Stage) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool) (@Transfer.Prog.models_empty q122) (@Transfer.tr_std q122 Type Bool) :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q4 _ (fun i => Fin 12) (@Transfer.Prog.models_empty q122) (@Transfer.tr_std q122 Type (Fin 12)) :); have q173 := (fun (q123 : ShelfModel.Sample → Type)
        (q124 : Rep q122 S q123) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ S _ q123 (@Transfer.Prog.models_empty q122) q124 :); have q171 := (fun (q125 : ShelfModel.Sample → ℕ) (q126 : Rep q122 n q125) =>
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q125 (@Transfer.Prog.models_empty q122) q126 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q130 :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q125 i)) (@Transfer.Prog.models_empty q122) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i =>
        Bool) q132 (@Transfer.tr_std q122 Type Bool) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q25 _ (fun i => Fin (q125 i) × Bool)
        (@Transfer.Prog.models_empty q122) q134 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q125 i * q125 i) (@Transfer.Prog.models_empty q122) (@Transfer.Prog.rep_read q122 _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push q122 _ _ _ _ n _ q125 q130 q126)) :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q139 :); have q141 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ q35 _ (fun i => Fin (q125 i * q125 i)) q138 q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q141 :); have q169 := (fun (q127 : ShelfModel.Sample → Type)
        (q128 : Rep q122 T q127) => have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ T _ q127 (@Transfer.Prog.models_empty q122) q128 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q38 _ (fun i =>
        Fin 12 → Fin (q125 i * q125 i)) q137 q142 :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => q127 i × (Fin 12 → Fin
        (q125 i * q125 i))) q136 q144 :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q44 _ (fun i => Bool × q127 i × (Fin 12 → Fin
        (q125 i * q125 i))) q135 q146 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Cabin n T) _ (fun i => (Fin
        (q125 i) × Bool) × Bool × q127 i × (Fin 12 → Fin (q125 i * q125 i))) q129 q148 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q149 :); have q168 := (fun (q151 : Reidx q122)
        (q152 : (i : ShelfModel.Sample) → Port (q123 (q151.run i)) ((Fin (q125 (q151.run i)) × Bool) × Bool × q127 (q151.run i) × (Fin 12 → Fin (q125 (q151.run i) * q125 (q151.run i))))) (q153 : Rep q151.stage a q152) =>
        have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ S _ (fun i => q123 (q151.run i)) (@Transfer.Prog.models_empty q151.stage) (Rep.reidx q124 q151) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q125 (q151.run i)) q156 (Rep.reidx q126 q151) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ T _ (fun i => q127 (q151.run i)) q157 (Rep.reidx q128 q151) :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q52 _ a _ q152 q158 q153 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q32 _ (fun i => q125 (q151.run i) * q125 (q151.run i)) (@Transfer.Prog.models_empty q151.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q151.stage) (Rep.reidx q126 q151)) (Rep.reidx q126 q151))) :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q161 :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Fin (q125 (q151.run i) * q125 (q151.run i))) q156 q162 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q163 :);
        have q166 := (fun (q154 : ShelfModel.Sample → Fin 12) (q155 : Rep q151.stage j q154) => have q160 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q4 _ j _ q154 q159 q155 :); have q165 := (@Transfer.Prog.fits q151.stage
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) × Fin 12) (fun ρ => Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2 * ρ.1.1.1.2))) (fun ρ =>
        Port.sub ρ.1.2 (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (ρ.1.1.1.2 * ρ.1.1.1.2)) ρ.2))))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) × Port ρ.1.1.2
        ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Fin 12) q4 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Type) (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
        (ρ.1.2 * ρ.1.2)))) q52 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty S) n) T) a) j) q104 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q123 (q151.run i)⟩, q125 (q151.run i)⟩, q127 (q151.run i)⟩, q152 i⟩, q154 i⟩) q160 q164 :); (Transfer.doneBase q151.stage _ q165 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151.stage Type (Fin 12)) q166 :) :); (Transfer.discharge _ _ q52 _ _ q150 q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 (Type 1) Type) q169 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 Type ℕ) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 (Type 1) Type) q173 :)
      have q195 := fun (q1 : ShelfModel.Stage) => have q193 := (fun (q2 : ShelfModel.Sample → Fin 12) (q3 : Rep q1 i q2) => have q191 := (fun (q5 : ShelfModel.Sample → Fin 12) (q6 : Rep q1 j q5) => have q7 := (Transfer.tr_not _ _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q6) :); have q190 : (∀ (q8 : Reidx q1), (∀ (i : ShelfModel.Sample), ¬q2 (q8.run i) = q5 (q8.run i)) → Transfer.Need q8.stage (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first
                                                 (std Type) T) (std ℕ) n) (std Type) S) (hpOrth (spare a i) (spare a j))) := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), ¬q2 (q8.run i) = q5 (q8.run i)) => let q10 := (q8.stage :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool) (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 Type Bool) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q4 _
        (fun i => Fin 12) (@Transfer.Prog.models_empty q10) (@Transfer.tr_std q10 Type (Fin 12)) :); have q188 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 S q11) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ S _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q186 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10 n q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q14
        (@Transfer.Prog.models_empty q10) q15 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin n) _ (fun i => Fin (q14 i))
        (@Transfer.Prog.models_empty q10) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q22 _ (fun i => Bool) q21 (@Transfer.tr_std q10 Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q25 _ (fun i => Fin (q14 i) × Bool) (@Transfer.Prog.models_empty q10) q24 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q14 q19 q15 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q14 i * q14 i)
        (@Transfer.Prog.models_empty q10) q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Fin (q14 i * q14 i)) q29 q34 :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q184 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q10 T q16) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ T _ q16
        (@Transfer.Prog.models_empty q10) q17 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q38 _ (fun i => Fin 12 → Fin (q14 i * q14 i)) q28 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => q16 i × (Fin 12 → Fin (q14 i * q14 i))) q27 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q44 _ (fun i => Bool × q16 i × (Fin 12 → Fin (q14 i * q14 i))) q26 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Cabin n T) _ (fun i => (Fin (q14 i) × Bool) × Bool × q16 i × (Fin 12 → Fin (q14 i * q14 i))) q18 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q47 :); have q183 := (fun (q49 : Reidx q10) (q50 : (i : ShelfModel.Sample) → Port (q11 (q49.run i)) ((Fin (q14 (q49.run i)) × Bool) × Bool × q16 (q49.run i) × (Fin 12 → Fin (q14 (q49.run i) * q14 (q49.run i)))))
        (q51 : Rep q49.stage a q50) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ S _ (fun i => q11 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q12 q49) :); have q54 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q15 q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q49.run i)) q54
        (Rep.reidx q15 q49) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q14 (q49.run i) * q14
        (q49.run i)) (@Transfer.Prog.models_empty q49.stage) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Fin (q14
        (q49.run i) * q14 (q49.run i))) q53 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Fin (q14 (q49.run i) * q14 (q49.run i))) q59 q58 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q14 (q49.run i)) q53 (Rep.reidx q15 q49) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ T _ (fun i => q16 (q49.run i)) q116 (Rep.reidx q17 q49) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) q52 _ a _ q50 q117 q51 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Fin 12) q4 _ i _
        (fun i => q2 (q8.run (q49.run i))) q118 (Rep.reidx (Rep.reidx q3 q8) q49) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q115) _ q119 :); have q121 := (@Transfer.Prog.models_push q49.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q104 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty S) q35) q35) (spare a i) (fun i => ⟨⟨⟨PUnit.unit, q11 (q49.run i)⟩, Fin (q14 (q49.run i) * q14 (q49.run i))⟩, Fin (q14 (q49.run i) * q14 (q49.run i))⟩) (fun i =>
        Port.sub (q50 i) (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (q14 (q49.run i) * q14 (q49.run i))) (q2 (q8.run (q49.run i)))))))) q60 q120 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q175) _ (@Transfer.Prog.models_push _ _ _ q4 _ j _ _ q118 (@Rep.reidx q10 q4 _ j _ (@Rep.reidx q1 q4 _ j q5 q6 q8) q49)) :); have q177 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) q104 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q104
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty S) q35) q35)
        (spare a i)) (spare a j) (fun i => ⟨⟨⟨⟨PUnit.unit, q11 (q49.run i)⟩, Fin (q14 (q49.run i) * q14 (q49.run i))⟩, Fin (q14 (q49.run i) * q14 (q49.run i))⟩, Port.sub (q50 i) (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd
        (Port.coord (fun a => Fin (q14 (q49.run i) * q14 (q49.run i))) (q2 (q8.run (q49.run i)))))))⟩) (fun i => Port.sub (q50 i) (Port.sub Port.snd (Port.sub Port.snd (Port.sub Port.snd (Port.coord (fun a => Fin (q14 (q49.run i) * q14
        (q49.run i))) (q5 (q8.run (q49.run i)))))))) q121 q176 :); have q178 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q177 :); have q181 := (fun (q179 : ShelfModel.Sample) => @q0 _ _ (q9 (q49.run q179)) (q11
        (q49.run q179)) (q14 (q49.run q179)) (q16 (q49.run q179)) (q50 q179) :); have q182 := (Transfer.finish (hpOrth (spare a i) (spare a j)) _ q178 q181 :); (Transfer.doneBase q49.stage _ q182 :) :);
        (Transfer.discharge _ _ q52 _ _ q48 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q188 :) :); (Transfer.dischargeProof _ _ _ h _ q7 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin 12)) q191 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin 12)) q193 :)
      exact Transfer.doneClose _ _ q195); clear S T n a i orth_spare j h; intro i j h S n T a)
  exact ((((Port.coord_orth _ h).inside _).inside _).inside _).inside _

end Air

lemma hpOrth.sub_left {A B C : Obj.{0}} {x : HP S A} {y : HP S B}
    (h : hpOrth x y) (z : HP A C) : hpOrth (hpSub x z) y := by
  (suffices q0 : ∀ {S A B : Type} {x : Port S A} {y : Port S B}, Port.Orth x y → ∀ {C : Type} (z : Port A C), Port.Orth (Port.sub x z) y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q63 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q61 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 B q6) => have q60 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2
        (q11.run i)) (q4 (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q15 :); have q59 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Port (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i)))) (q19 : Rep q17.stage y q18) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run i)) q22
        (@Rep.reidx _ _ _ x q12 q13 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q24 :);
        have q58 := (fun (q26 : Reidx q17.stage) (q27 : ∀ (i : ShelfModel.Sample), Port.Orth (q12 (q17.run (q26.run i))) (q18 (q26.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q4 (q11.run (q17.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q26) :); have q56 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q26.stage C q28) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ C _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q31 :); have q55 := (fun (q33 : Reidx q26.stage)
        (q34 : (i : ShelfModel.Sample) → Port (q4 (q11.run (q17.run (q26.run (q33.run i))))) (q28 (q33.run i))) (q35 : Rep q33.stage z q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q26) q33 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run (q26.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ C _ (fun i => q28 (q33.run i)) q37 (Rep.reidx q29 q33) :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q17) q26) q33 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ (fun i => q6 (q11.run (q17.run (q26.run (q33.run i))))) q38 q39 :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q11) q17) q26) q33 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q11.run (q17.run (q26.run (q33.run i))))) q37 q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ C _ (fun i => q28 (q33.run i)) q42 (Rep.reidx q29 q33) :); have q44 := (Rep.reidx (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q12 q13 q17) q26) q33 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q12 (q17.run (q26.run (q33.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A C) _ z _ q34 q45 q35 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A C x z) _ q46 :); have q48 := (@Transfer.Prog.models_push q33.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S C) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) C) B) (hpSub x z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run
        (q26.run (q33.run i))))⟩, q28 (q33.run i)⟩, q6 (q11.run (q17.run (q26.run (q33.run i))))⟩) (fun i => Port.sub (q12 (q17.run (q26.run (q33.run i)))) (q34 i)) q40 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ (fun i => q18 (q26.run (q33.run i))) q48 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q18 q19 q26) q33) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q49 :);
        have q53 := (fun (q51 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q27 (q33.run q51)) (q28 (q33.run q51)) (q34 q51) :); (Transfer.doneBase q33.stage _ (Transfer.finish (hpOrth (hpSub x z) y) _ q50 q53) :) :); (Transfer.discharge _ _
        (HP A C) _ _ q32 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage (Type 1) Type) q56 :) :); (Transfer.dischargeProof _ _ _ h _ q25 q58 :) :); (Transfer.discharge _ _ (HP S B) _ _ q16 q59 :) :);
        (Transfer.discharge _ _ (HP S A) _ _ q10 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :)
      exact Transfer.doneClose _ _ q67); clear S sub_left A B C x y h z; intro S A B x y h C z)
  exact h.sub_left _

lemma hpOrth.sub_right {A B C : Obj.{0}} {x : HP S A} {y : HP S B}
    (h : hpOrth x y) (z : HP B C) : hpOrth x (hpSub y z) :=
  (h.symm.sub_left z).symm

namespace Air

variable (a : Air S n T) (i : fixed (Fin 12)) {m : ℕˢ} (h : m ∣ n*n)

lemma orth_mix_wing : hpOrth a.mix (a.wing i h) :=
  (a.orth_mix_spare i).sub_right _

lemma orth_probe_wing : hpOrth a.probe (a.wing i h) :=
  (a.orth_probe_spare i).sub_right _

lemma orth_tank_wing : hpOrth a.tank (a.wing i h) :=
  (a.orth_tank_spare i).sub_right _

variable {i h}

lemma orth_wing {j : fixed (Fin 12)} {m' : ℕˢ} {h' : m' ∣ n*n} (hne : i ≠ j) :
    hpOrth (a.wing i h) (a.wing j h') :=
  ((a.orth_spare hne).sub_left _).sub_right _

end Air

def cabinAir (n : ℕˢ) (T : Obj.{0}) : Air (Cabin n T) n T :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Port ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2)))) ((Fin
    (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2))))) (fun ρ => Port.full (Equiv.refl ((Fin (delta% (delta% ρ.1).2) × Bool) × Bool × (delta% ρ.2) × (Fin 12 → Fin
    ((delta% (delta% ρ.1).2) * (delta% (delta% ρ.1).2)))))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) T) (HP (Cabin n T)
    (Cabin n T)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       let q25 := ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))
       have q38 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Fin 12)) _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q36 := (fun (q2 : ShelfModel.Sample → ℕ)
         (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Bool) _ (fun i => Bool) q10
         (@Transfer.tr_std q1 Type Bool) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (HFin n) (fixed Bool)) _ (fun i => Fin
         (q2 i) × Bool) (@Transfer.Prog.models_empty q1) q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q7 q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
         (@instMulHy._proof_1 ℕ instMulNat n n) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * n) _ (fun i => q2 i * q2 i) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (n * n)) _ (fun i => Fin (q2 i * q2 i)) q16 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
         have q34 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 T q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ T _ q4 q7 q5 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ T _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr (fixed (Fin 12)) (HFin (n * n))) _ (fun i => Fin 12 → Fin (q2 i * q2 i)) q15 q22 :);
         have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => q4 i × (Fin 12 → Fin (q2 i * q2 i))) q14 q24 :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (fixed Bool) q25) _ (fun i => Bool × q4 i × (Fin 12 → Fin
         (q2 i * q2 i))) q13 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Cabin n T) _ (fun i => (Fin
         (q2 i) × Bool) × Bool × q4 i × (Fin 12 → Fin (q2 i * q2 i))) (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Cabin n T) _ (fun i => (Fin
         (q2 i) × Bool) × Bool × q4 i × (Fin 12 → Fin (q2 i * q2 i))) q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q31 :); have q33 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × Type)
         (fun ρ => Port ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2))) ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin (ρ.1.2 * ρ.1.2)))) (fun ρ => Port.full (Equiv.refl ((Fin ρ.1.2 × Bool) × Bool × ρ.2 × (Fin 12 → Fin
         (ρ.1.2 * ρ.1.2))))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) T) (HP (Cabin n T) (Cabin n T)) (fun i =>
         ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q8 q32 :); (Transfer.doneBase q1 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
       exact Transfer.doneClose _ _ q38))

lemma hcard_Cabin :
    hcard (Cabin n T) = (n*2) * (2 * (hcard T * (n*n)^(12:ℕ))) := by
  (suffices q0 : ∀ {n : ℕ} {T : Type}, Nat.card ((Fin n × Bool) × Bool × T × (Fin (OfNat.ofNat (nat_lit 12)) → Fin (n * n))) = n * Nat.cast (nat_lit 2) * (Nat.cast (nat_lit 2) * (Nat.card T * (n * n) ^ OfNat.ofNat (nat_lit 12))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q18 := n * n
      let q25 := ProdObj T (Arr (fixed (Fin 12)) (HFin q18))
      have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q33 := q18 ^ 12
      let q34 := hcard T * q33
      let q35 := 2 * q34
      have q42 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 12 q18
      have q58 := fun (q1 : ShelfModel.Stage) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Fin 12)) _ (fun i => Fin 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin 12)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q56 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Bool) _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (HFin n) (fixed Bool)) _ (fun i => Fin (q2 i) × Bool) (@Transfer.Prog.models_empty q1) q11 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q7 q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n n) _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => q2 i * q2 i)
        (@Transfer.Prog.models_empty q1) q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin q18) _ (fun i => Fin (q2 i * q2 i)) q15 q20 :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q7 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * 2) _ (fun i => q2 i * Nat.cast 2)
        (@Transfer.Prog.models_empty q1) q37 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q19 :); have q54 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 T q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ T _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr (fixed (Fin 12)) (HFin q18)) _ (fun i => Fin 12 → Fin (q2 i * q2 i)) q14 q22 :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => q4 i × (Fin 12 → Fin (q2 i * q2 i))) q13 q24 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (fixed Bool) q25) _ (fun i => Bool × q4 i × (Fin 12 → Fin
        (q2 i * q2 i))) q12 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Cabin n T) _ (fun i => (Fin
        (q2 i) × Bool) × Bool × q4 i × (Fin 12 → Fin (q2 i * q2 i))) (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Cabin n T)) _ q30 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 T) _ q14 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard T) _ (fun i => Nat.card (q4 i)) (@Transfer.Prog.models_empty q1) q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q33 _ (fun i => (q2 i * q2 i) ^ 12 :) q41 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hcard T) q33) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q34 _ (fun i => Nat.card (q4 i) * (q2 i * q2 i) ^ 12 :) q39 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q34) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q35 _ (fun i => Nat.cast 2 * (Nat.card (q4 i) * (q2 i * q2 i) ^ 12) :) q38 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (n * 2) q35) _ q48 :); have q50 := (Transfer.tr_eq _ _
        (hcard (Cabin n T)) _ _ _ q31 q49 :); have q52 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 q51) (q4 q51) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
      exact Transfer.doneClose _ _ q58); clear T n hcard_Cabin; intro n T)
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  simp

end OAI.NumberTheory.RankCircuits.Pas
