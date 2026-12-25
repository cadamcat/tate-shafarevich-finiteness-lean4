-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.Ops
public import OAI.NumberTheory.RankCircuits.HX.Hom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096
variable {G : Scale} {kx : Sig G} {C : HX G kx}

set_option maxHeartbeats 4000000 in
/-- Scalar/gate action by legal HX arrows.
Maps are total, used at admissible operations. -/
structure Action (e : (fixed Env)) (S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))) (V : C.Obj) where
  scalar : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) → (V ⟶ₕ V)
  gate : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) → (V ⟶ₕ V)
  legal_scalar : Legal scalar
  legal_gate : Legal gate
  identity : scalar (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (fun ρ => Stock.identity (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock
    (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
    (fixed Env) Transfer.Prog.empty e) S) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
    (fixed Env) Transfer.Prog.empty e) S)) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e
                         have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 e q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                           (q6 : Rep q4.stage S q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q9 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7) _ S _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Stock.Scalar ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.2) (fun ρ => Stock.identity ρ.2) _ (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ =>
                           Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7) q7 S)) _ q9 q10 :);
                           (Transfer.doneBase q4.stage _ q11 :) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Stock ρ.2.d) _ _ q13 :); (Transfer.discharge _ _ _ _ _ q14 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q15 :)
                         exact Transfer.doneClose _ _ q17))) = HX.Hom.id V
  mul {a b : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} : 
                            (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                              ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2))
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                              (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                              (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                              (fixed Env) Transfer.Prog.empty e) S) a)) → 
                                            (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                              ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar
                                              (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                              (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) b)) →
    scalar (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) × Stock.Scalar (delta% (delta% ρ.1).2)) (fun ρ => Stock.Scalar (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
      Stock.mul (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Stock.Scalar
      (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d)
      (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a) b)
      (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (by
               (set_option backward.isDefEq.respectTransparency false in
                let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e
                let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7
                let q15 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8 q7 S)
                have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 e q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                  (q6 : Rep q4.stage S q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q10 :); have q28 := (fun (q12 : Reidx q4.stage)
                  (q13 : (i : ShelfModel.Sample) → Stock.Scalar (q5 (q12.run i))) (q14 : Rep q12.stage a q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run i)))
                  (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :);
                  have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q17 :); have q27 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Stock.Scalar (q5 (q12.run (q19.run i))))
                  (q21 : Rep q19.stage b q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                  (Rep.reidx q3 q4) q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run (q19.run i))) q22 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q12) q19) :);
                  have q24 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q15 _ a _ (fun i => q13 (q19.run i)) q23 (Rep.reidx q14 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                  Stock.Scalar ρ.1.2) q15 _ b _ q20 q24 q21 :); have q26 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => Stock.mul ρ.1.1.2 ρ.1.2 ρ.2) _ q15 _ q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :);
                  (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ _ _ _ q18 q27 :) :); (Transfer.discharge _ _ _ _ _ q11 q28 :) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q30 :); (Transfer.discharge _ _ _ _ _ q31 q29 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q32 :)
                exact Transfer.doneClose _ _ q34))) = (scalar a).comp (scalar b)
  add_scalar {a b : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} : 
                                   (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                     ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2))
                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                     (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                     (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                     Env) (fixed Env) Transfer.Prog.empty e) S) a)) → 
                                                   (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                                     ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ =>
                                                     Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
                                                     ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                     (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) b)) → 
                                                                   (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) × Stock.Scalar (delta% (delta% ρ.1).2)) (fun ρ => Scalar
                                                                      (delta% (delta% (delta% ρ.1).1).2) ((delta% (delta% ρ.1).2) + (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar
                                                                     (delta% ρ.2)) (fun ρ => Stock.Scalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar
                                                                     (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))
                                                                     (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock
                                                                     (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
                                                                     ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                                                     (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a) b)) →
    scalar (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) × Stock.Scalar (delta% (delta% ρ.1).2)) (fun ρ => Stock.Scalar (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
      (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Stock.Scalar (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
      ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a) b) (Transfer.Prog.readType
      ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (by
               (set_option backward.isDefEq.respectTransparency false in
                let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e
                let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7
                let q15 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8 q7 S)
                have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 e q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                  (q6 : Rep q4.stage S q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q10 :); have q28 := (fun (q12 : Reidx q4.stage)
                  (q13 : (i : ShelfModel.Sample) → Stock.Scalar (q5 (q12.run i))) (q14 : Rep q12.stage a q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run i)))
                  (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :);
                  have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q17 :); have q27 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Stock.Scalar (q5 (q12.run (q19.run i))))
                  (q21 : Rep q19.stage b q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                  (Rep.reidx q3 q4) q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run (q19.run i))) q22 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q12) q19) :);
                  have q24 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) q15 _ a _ (fun i => q13 (q19.run i)) q23 (Rep.reidx q14 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                  Stock.Scalar ρ.1.2) q15 _ b _ q20 q24 q21 :); have q26 := (Transfer.Prog.fits _ (fun ρ => Stock.Scalar ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) _ q15 _ q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :);
                  (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ _ _ _ q18 q27 :) :); (Transfer.discharge _ _ _ _ _ q11 q28 :) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q30 :); (Transfer.discharge _ _ _ _ _ q31 q29 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q32 :)
                exact Transfer.doneClose _ _ q34))) = scalar a + scalar b
  add_gate {a b : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} : 
                                (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                  ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                  (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                  (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                  (fixed Env) Transfer.Prog.empty e) S) a)) → 
                                              (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                                ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table
                                                (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
                                                ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) b)) → 
                                                            (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) × Stock.Table (delta% (delta% ρ.1).2)) (fun ρ => Gate
                                                               (delta% (delta% (delta% ρ.1).1).2) ((delta% (delta% ρ.1).2) + (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table
                                                              (delta% ρ.2)) (fun ρ => Stock.Table (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                                              (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))
                                                              (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock
                                                              (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env)
                                                              (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                              (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
                                                              (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                              (fixed Env) Transfer.Prog.empty e) S) a) b)) →
    gate (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) × Stock.Table (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
      (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Stock.Table (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
      ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a) b) (Transfer.Prog.readType
      ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (by
             (set_option backward.isDefEq.respectTransparency false in
              let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e
              let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7
              let q15 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8 q7 S)
              have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 e q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                (q6 : Rep q4.stage S q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q10 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q10 :); have q28 := (fun (q12 : Reidx q4.stage)
                (q13 : (i : ShelfModel.Sample) → Stock.Table (q5 (q12.run i))) (q14 : Rep q12.stage a q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run i)))
                (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :);
                have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q17 :); have q27 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Stock.Table (q5 (q12.run (q19.run i))))
                (q21 : Rep q19.stage b q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q4) q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run (q19.run i))) q22 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q12) q19) :);
                have q24 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q15 _ a _ (fun i => q13 (q19.run i)) q23 (Rep.reidx q14 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                Stock.Table ρ.1.2) q15 _ b _ q20 q24 q21 :); have q26 := (Transfer.Prog.fits _ (fun ρ => Stock.Table ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) _ q15 _ q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :);
                (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ _ _ _ q18 q27 :) :); (Transfer.discharge _ _ _ _ _ q11 q28 :) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q30 :); (Transfer.discharge _ _ _ _ _ q31 q29 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q32 :)
              exact Transfer.doneClose _ _ q34))) = gate a + gate b
  post {u : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} {a : 
                              (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                (fixed Env) Transfer.Prog.empty e) S))} : 
                                            (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                              ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar
                                              (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                              (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) u)) → 
                                                            (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2))
                                                               (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock
                                                              (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env)
                                                              (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                              (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
                                                              (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                              (fixed Env) Transfer.Prog.empty e) S) a)) →
    gate (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) × Stock.Table (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Stock.post
      (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Stock.Table (delta% (delta% ρ.1).2))
      (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))
      (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2))
      (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) u) a)
      (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (by
             (set_option backward.isDefEq.respectTransparency false in
              let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e
              let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7
              let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8 q7 S
              let q22 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q15
              have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 e q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                (q6 : Rep q4.stage S q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q10 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q10 :); have q29 := (fun (q12 : Reidx q4.stage)
                (q13 : (i : ShelfModel.Sample) → Stock.Scalar (q5 (q12.run i))) (q14 : Rep q12.stage u q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run i)))
                (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :);
                have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q17 :); have q28 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Stock.Table (q5 (q12.run (q19.run i))))
                (q21 : Rep q19.stage a q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q4) q12) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run (q19.run i))) q23 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q12) q19) :);
                have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q15) _ u _ (fun i => q13 (q19.run i)) q24
                (Rep.reidx q14 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q22 _ a _ q20 q25 q21 :); have q27 := (Transfer.Prog.fits _ (fun ρ => Stock.Table ρ.1.1.2) (fun ρ =>
                Stock.post ρ.1.1.2 ρ.1.2 ρ.2) _ q22 _ q26 (@Transfer.Prog.rep_readType _ _ _ q15 _ q24) :); (Transfer.doneBase q19.stage _ q27 :) :); (Transfer.discharge _ _ _ _ _ q18 q28 :) :); (Transfer.discharge _ _ _ _ _ q11 q29 :) :);
                have q31 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q31 :);
                (Transfer.discharge _ _ _ _ _ q32 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q33 :)
              exact Transfer.doneClose _ _ q35))) = (scalar u).comp (gate a)
  pre {a : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} {u : 
                            (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                              (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                              (fixed Env) Transfer.Prog.empty e) S))} : 
                                           (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                             ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table
                                             (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                             (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a)) → 
                                                         (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Scalar (delta% ρ.2)) (fun ρ => Scalar (delta% (delta% ρ.1).2) (delta% ρ.2))
                                                            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock
                                                           (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env)
                                                           (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                           (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
                                                           (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                           (fixed Env) Transfer.Prog.empty e) S) u)) →
    gate (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) × Stock.Scalar (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Stock.pre
      (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Stock.Scalar (delta% (delta% ρ.1).2))
      (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Scalar (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))
      (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
      (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a) u)
      (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (by
             (set_option backward.isDefEq.respectTransparency false in
              let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e
              let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q7
              let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q8 q7 S
              let q16 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) q15
              have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Env) (q3 : Rep q1 e q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Stock (q2 (q4.run i)).d)
                (q6 : Rep q4.stage S q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                have q10 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q10 :); have q29 := (fun (q12 : Reidx q4.stage)
                (q13 : (i : ShelfModel.Sample) → Stock.Table (q5 (q12.run i))) (q14 : Rep q12.stage a q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run i)))
                (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run i)) q17 (Rep.reidx q6 q12) :);
                have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Scalar ρ.2) _ _ q18 :); have q28 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → Stock.Scalar (q5 (q12.run (q20.run i))))
                (q22 : Rep q20.stage u q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ (fun i => q2 (q4.run (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q4) q12) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q8 _ S _ (fun i => q5 (q12.run (q20.run i))) q23 (@Rep.reidx _ q8 _ S _ (Rep.reidx q6 q12) q20) :);
                have q25 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.2) q16 _ a _ (fun i => q13 (q20.run i)) q24 (Rep.reidx q14 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stock.Scalar ρ.1.2)
                (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Scalar ρ.2) q15) _ u _ q21 q25 q22 :); have q27 := (Transfer.Prog.fits _ (fun ρ => Stock.Table ρ.1.1.2) (fun ρ =>
                Stock.pre ρ.1.1.2 ρ.1.2 ρ.2) _ q16 _ q26 (@Transfer.Prog.rep_readType _ _ _ q15 _ q24) :); (Transfer.doneBase q20.stage _ q27 :) :); (Transfer.discharge _ _ _ _ _ q19 q28 :) :); (Transfer.discharge _ _ _ _ _ q11 q29 :) :);
                have q31 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q31 :);
                (Transfer.discharge _ _ _ _ _ q32 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Env) q33 :)
              exact Transfer.doneClose _ _ q35))) = (gate a).comp (scalar u)
  missing {a : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} : 
                             (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                               ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                               (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                               (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                               (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                               (fixed Env) Transfer.Prog.empty e) S) a)) → 
                                           (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Missing (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
                                              (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock
                                             (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock
                                             (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                             Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a)) → gate a = 0
  square {a b c d : (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S))} :
    (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d)
      (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) a)) → 
                  (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock
                    (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ =>
                    Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ =>
                    Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) b)) → 
                                (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                  ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2))
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                  (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                  (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                  (fixed Env) Transfer.Prog.empty e) S) c)) → 
                                              (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) (fun ρ => Gate (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
                                                ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table
                                                (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push
                                                ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                                                (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S) d)) →
    (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) × Stock.Table (delta% (delta% ρ.1).2)) × Stock.Table (delta% (delta% (delta% ρ.1).1).2)) × Stock.Table
       (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Square (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
       (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table
      (delta% ρ.2)) × Stock.Table (delta% (delta% ρ.1).2)) × Stock.Table (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Stock.Table (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock
      (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock
      (delta% ρ.2).d) × Stock.Table (delta% ρ.2)) × Stock.Table (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ =>
      Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) × Stock.Table (delta% ρ.2))
      (fun ρ => Stock.Table (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock
      (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ => Stock.Table (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock (delta% ρ.2).d) (fun ρ =>
      Stock.Table (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e) S)) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e)) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
      (fixed Env) Transfer.Prog.empty e) S) a) b) c) d)) → (gate a).comp (gate b) = (gate c).comp (gate d)


end OAI.NumberTheory.EllipticRank.Housing
