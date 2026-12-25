-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Guards
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace NF
open Classical
universe uP uQ uI
variable (k : NF) (P : Obj.{uP}) (Q : Obj.{uQ}) (I : Obj.{uI})

section
local notation "A" => (P ⟶ᵢ k.mat I I)

instance : Zero A := ⟨(Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => 0)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) (Arr P (mat k I I)) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                             (Type _)) _ I _ q4 q8 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.models_push _
                             (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 q11 q5 :); have q18 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                             (fixed StationField) _ k _ q6 q9 q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6 q12 q7 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q4 i) (q4 i) (q6 i).K) q8 q14 :);
                             have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ =>
                             ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (fun ρ => 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _)
                             (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) (Arr P (mat k I I)) (fun i =>
                             ⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩) q10 q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q1 (Type _) (Type _)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q22 :)
                           exact Transfer.doneClose _ _ q24)))⟩
instance : One A := ⟨(Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => 1)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) (Arr P (mat k I I)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                            (Type _)) _ I _ q4 q8 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.models_push _
                            (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 q11 q5 :); have q18 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                            (fixed StationField) _ k _ q6 q9 q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6 q12 q7 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q4 i) (q4 i) (q6 i).K) q8 q14 :);
                            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ =>
                            ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (fun ρ => 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                            Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) (Arr P (mat k I I)) (fun i =>
                            ⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩) q10 q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q1 (Type _) (Type _)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q22 :)
                          exact Transfer.doneClose _ _ q24)))⟩
instance : Add A := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)
  (delta% ρ.2).K)) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) (fun ρ =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ =>
  (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)
  (delta% ρ.2).K)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (Arr P (mat k I I)) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Arr P (mat k I I)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) x) y) (Arr P (mat k I I)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     let q18 := Arr P (mat k I I)
                                     have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q45 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 q9 q5 :);
                                       have q43 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6 q10 q7 :);
                                       have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                       (fun i => Matrix (q4 i) (q4 i) (q6 i).K) q8 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q42 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2
                                       (q15.run i) → Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q6 (q15.run i)).K) (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _
                                       (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4
                                       (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q5 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run i)) q20
                                       (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :);
                                       have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                       (fun i => Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q6 (q15.run i)).K) q19 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q41 := (fun (q26 : Reidx q15.stage)
                                       (q27 : (i : ShelfModel.Sample) → q2 (q15.run (q26.run i)) → Matrix (q4 (q15.run (q26.run i))) (q4 (q15.run (q26.run i))) (q6 (q15.run (q26.run i))).K) (q28 : Rep q26.stage y q27) =>
                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
                                       (Rep.reidx q3 q15) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q5 q15) q26) :);
                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q15.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q7 q15) q26) :);
                                       have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q18 _ x _ (fun i => q16 (q26.run i)) q31 (@Rep.reidx _ q18 _ x q16 q17 q26) :);
                                       have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q18 _ y _ q27 q32 q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ I _ (fun i => q4 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q5 q15) q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run (q26.run i))) q34 (Rep.reidx (Rep.reidx q5 q15) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ (fun i => q6 (q15.run (q26.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q26) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q36 :);
                                       have q38 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q4 (q15.run (q26.run i))) (q4 (q15.run (q26.run i))) (q6 (q15.run
                                       (q26.run i))).K) q29 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q26.stage
                                       ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                       ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                                       ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q18 (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField)
                                       (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) Transfer.Prog.empty P) I) k) x) y) q18 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run i))⟩, q4 (q15.run (q26.run i))⟩, q6 (q15.run (q26.run i))⟩, q16 (q26.run i)⟩, q27 i⟩) q33 q39 :);
                                       (Transfer.doneBase q26.stage _ q40 :) :); (Transfer.discharge _ _ q18 _ _ q25 q41 :) :); (Transfer.discharge _ _ q18 _ _ q14 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                       (Type 1) StationField) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q47 :)
                                     exact Transfer.doneClose _ _ q49))⟩
instance : Sub A := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)
  (delta% ρ.2).K)) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) (fun ρ =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ =>
  (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)
  (delta% ρ.2).K)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (Arr P (mat k I I)) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Arr P (mat k I I)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) x) y) (Arr P (mat k I I)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     let q18 := Arr P (mat k I I)
                                     have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q45 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 q9 q5 :);
                                       have q43 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6 q10 q7 :);
                                       have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                       (fun i => Matrix (q4 i) (q4 i) (q6 i).K) q8 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q42 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2
                                       (q15.run i) → Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q6 (q15.run i)).K) (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _
                                       (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4
                                       (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q5 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run i)) q20
                                       (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :);
                                       have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                       (fun i => Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q6 (q15.run i)).K) q19 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q41 := (fun (q26 : Reidx q15.stage)
                                       (q27 : (i : ShelfModel.Sample) → q2 (q15.run (q26.run i)) → Matrix (q4 (q15.run (q26.run i))) (q4 (q15.run (q26.run i))) (q6 (q15.run (q26.run i))).K) (q28 : Rep q26.stage y q27) =>
                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
                                       (Rep.reidx q3 q15) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q5 q15) q26) :);
                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q15.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q7 q15) q26) :);
                                       have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q18 _ x _ (fun i => q16 (q26.run i)) q31 (@Rep.reidx _ q18 _ x q16 q17 q26) :);
                                       have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q18 _ y _ q27 q32 q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ I _ (fun i => q4 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q5 q15) q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run (q26.run i))) q34 (Rep.reidx (Rep.reidx q5 q15) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ (fun i => q6 (q15.run (q26.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q26) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q36 :);
                                       have q38 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q4 (q15.run (q26.run i))) (q4 (q15.run (q26.run i))) (q6 (q15.run
                                       (q26.run i))).K) q29 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q26.stage
                                       ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                       ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push
                                       ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q18 (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField)
                                       (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) Transfer.Prog.empty P) I) k) x) y) q18 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q26.run i))⟩, q4 (q15.run (q26.run i))⟩, q6 (q15.run (q26.run i))⟩, q16 (q26.run i)⟩, q27 i⟩) q33 q39 :);
                                       (Transfer.doneBase q26.stage _ q40 :) :); (Transfer.discharge _ _ q18 _ _ q25 q41 :) :); (Transfer.discharge _ _ q18 _ _ q14 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                       (Type 1) StationField) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q47 :)
                                     exact Transfer.doneClose _ _ q49))⟩
instance : Neg A := ⟨fun x => Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K)) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Arr P (mat k I I)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) x) (Arr P (mat k I I)) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                     (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                     (GermKit.U.standard (Type _)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 q9 q5 :); have q31 := (fun
                                     (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6 q10 q7 :);
                                     have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                     (fun i => Matrix (q4 i) (q4 i) (q6 i).K) q8 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q29 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2
                                     (q15.run i) → Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q6 (q15.run i)).K) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _
                                     (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q4
                                     (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q15.run i)) q19 (Rep.reidx q7 q15) :);
                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (Arr P (mat k I I)) _ x _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                     (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q5 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                     (Type _)) _ I _ (fun i => q4 (q15.run i)) q22 (Rep.reidx q5 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q15.run i)) q23
                                     (Rep.reidx q7 q15) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                     (Type _)) _ (mat k I I) _ (fun i => Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q6 (q15.run i)).K) q18 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                     have q28 := (@Transfer.Prog.fits q15.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ =>
                                     ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => -ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (Arr P
                                     (mat k I I)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _)
                                     (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) x) (Arr P (mat k I I)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                                     (q15.run i)⟩, q4 (q15.run i)⟩, q6 (q15.run i)⟩, q16 i⟩) q21 q27 :); (Transfer.doneBase q15.stage _ q28 :) :); (Transfer.discharge _ _ (Arr P (mat k I I)) _ _ q14 q29 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q33 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q35 :)
                                   exact Transfer.doneClose _ _ q37))⟩
instance : SMul k.K A := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × (delta% (delta% (delta% ρ.1).1).2).K) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2)
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) • (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × (delta% (delta% (delta% ρ.1).1).2).K)
  (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (Arr P (mat k I I)) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (K k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
  (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) P) I) x) y) (Arr P (mat k I I)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                            (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q7 := (@Transfer.tr_std q4.stage (Type _) (Type _) :); have q10 := (@Transfer.tr_std q4.stage (Type _) (Type _) :); have q39 := (fun
                                            (q8 : ShelfModel.Sample → Type _) (q9 : Rep q4.stage P q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ q8
                                            (@Transfer.Prog.models_empty q4.stage) q9 :); have q38 := (fun (q11 : ShelfModel.Sample → Type _) (q12 : Rep q4.stage I q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                            (GermKit.U.standard (Type _)) _ I _ q11 (@Transfer.Prog.models_empty q4.stage) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                            (Type _)) _ I _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run i)) q15 (Rep.reidx q3 q4) :);
                                            have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                            (fun i => Matrix (q11 i) (q11 i) (q2 (q4.run i)).K) q13 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q36 := (fun (q20 : Reidx q4.stage)
                                            (q21 : (i : ShelfModel.Sample) → q8 (q20.run i) → Matrix (q11 (q20.run i)) (q11 (q20.run i)) (q2 (q4.run (q20.run i))).K) (q22 : Rep q20.stage y q21) => have q23 := (Transfer.Prog.models_push _
                                            (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q4) q20) :);
                                            have q24 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q20.run i)) q23 (Rep.reidx q9 q20) :); have q25 := (Transfer.Prog.models_push _
                                            (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q11 (q20.run i)) q24 (Rep.reidx q12 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (K k) _ x _ (fun i => q5
                                            (q20.run i)) q25 (Rep.reidx q6 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (Arr P (mat k I I)) _ y _ q21 q26 q22 :);
                                            have q28 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q9 q20) :);
                                            have q29 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q11 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q12 q20) :);
                                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q11 (q20.run i)) q29 (Rep.reidx q12 q20) :); have q31 := (Transfer.Prog.models_push _
                                            (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q20.run i))) q30 (Rep.reidx (Rep.reidx q3 q4) q20) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q11 (q20.run i)) (q11
                                            (q20.run i)) (q2 (q4.run (q20.run i))).K) q28 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (@Transfer.Prog.fits q20.stage
                                            ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × ρ.1.1.2.K) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K)
                                            (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × ρ.1.1.2.K) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (Arr P (mat k I I))
                                            (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => ρ.1.1.2.K) (K k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _)
                                            (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                            (fixed StationField) Transfer.Prog.empty k) P) I) x) y) (Arr P (mat k I I)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q20.run i))⟩, q8 (q20.run i)⟩, q11 (q20.run i)⟩, q5
                                            (q20.run i)⟩, q21 i⟩) q27 q34 :); (Transfer.doneBase q20.stage _ q35 :) :); (Transfer.discharge _ _ (Arr P (mat k I I)) _ _ q19 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ q10 q38 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ q7 q39 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2
                                            (@Transfer.Prog.models_empty q1) q3)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q42 :)
                                          exact Transfer.doneClose _ _ q44))⟩
instance [h : HFinite I] : Mul A :=
  ⟨fun x y => @Transfer.Prog.read ((ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun
    (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2).K)) => @HMul.hMul ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)
    ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (@instHMul ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (@Pi.instMul (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (fun a => Matrix
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun
    (i : (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) => @Matrix.instMulOfFintypeOfAddCommMonoid (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K
    (@Fintype.ofFinite (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact @Subtype.property ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ =>
                     Finite ρ.1.2) hpb0.fst.fst))) : ∀ (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K)), Finite (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) ρ)) _ _))) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) (fun (ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (Arr P (mat k I I)) (Transfer.Prog.push { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (Arr P (mat k I I)) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) => Finite (delta% (delta% ρ.1).2)) (HFinite I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) h) x) y) (Arr P (mat k I I)) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   let q12 := fixed StationField
                   let q23 := Arr P (mat k I I)
                   have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q54 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
                     have q7 := (@Transfer.tr_std q5.stage (Type _) (Type _) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                     (Rep.reidx q3 q5) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run i)) q14 (Rep.reidx q3 q5) :); have q53 := (fun (q8 : ShelfModel.Sample → Type _)
                     (q9 : Rep q5.stage P q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :); have q51 := (fun
                     (q10 : ShelfModel.Sample → StationField) (q11 : Rep q5.stage k q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ q10 q15 q11 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q2 (q5.run i)) (q2 (q5.run i)) (q10 i).K) q13 q17 :);
                     have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q50 := (fun (q20 : Reidx q5.stage) (q21 : (i : ShelfModel.Sample) → q8 (q20.run i) → Matrix (q2 (q5.run (q20.run i))) (q2 (q5.run
                     (q20.run i))) (q10 (q20.run i)).K) (q22 : Rep q20.stage x q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q20.run i))
                     (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q9 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q20.run i)))
                     (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q5) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q20.run i))) q25
                     (Rep.reidx (Rep.reidx q3 q5) q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ (fun i => q10 (q20.run i)) q26 (Rep.reidx q11 q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q2 (q5.run (q20.run i))) (q2 (q5.run (q20.run i))) (q10
                     (q20.run i)).K) q24 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q49 := (fun (q31 : Reidx q20.stage) (q32 : (i : ShelfModel.Sample) → q8 (q20.run (q31.run i)) → Matrix (q2
                     (q5.run (q20.run (q31.run i)))) (q2 (q5.run (q20.run (q31.run i)))) (q10 (q20.run (q31.run i))).K) (q33 : Rep q31.stage y q32) => have q35 := (fun (q34 : ShelfModel.Sample) => q6 (q20.run (q31.run q34)) :);
                     have q36 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q20.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q9 q20) q31) :);
                     have q37 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q20.run (q31.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q20) q31) :);
                     have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ (fun i => q10 (q20.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q11 q20) q31) :); have q39 := (@Transfer.Prog.models_assumeProof q31.stage
                     ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) q12 (Transfer.Prog.push
                     ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) h (fun i => ⟨⟨⟨PUnit.unit, q8
                     (q20.run (q31.run i))⟩, q2 (q5.run (q20.run (q31.run i)))⟩, q10 (q20.run (q31.run i))⟩) q35 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q23 _ x _ (fun i => q21
                     (q31.run i)) q39 (@Rep.reidx _ q23 _ x q21 q22 q31) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q23 _ y _ q32 q40 q33 :);
                     have q42 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q20.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx
                     (Rep.reidx q3 q5) q20) q31) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q20.run (q31.run i)))) q42 (Rep.reidx (Rep.reidx
                     (Rep.reidx q3 q5) q20) q31) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ (fun i => q10 (q20.run (q31.run i))) q43 (Rep.reidx (Rep.reidx q11 q20) q31) :);
                     have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q2
                     (q5.run (q20.run (q31.run i)))) (q2 (q5.run (q20.run (q31.run i)))) (q10 (q20.run (q31.run i))).K) q36 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
                     have q48 := (@Transfer.Prog.fits q31.stage
                     ((ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) × (ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)) (fun ρ =>
                     ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun
                     (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) × (ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)) => @HMul.hMul
                     (ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul
                     (ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.2) =>
                     @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2 ρ.1.1.2) _ _))) ρ.1.2 ρ.2) (Transfer.Prog.push
                     ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun
                     (ρ : (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q23
                     (Transfer.Prog.push { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite ρ.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField // Finite ρ.1.2 }) =>
                     ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q23 (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) =>
                     Finite ρ.1.2) (HFinite I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => StationField) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun
                     (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) I) k) h) x) y) q23 (fun i =>
                     ⟨⟨⟨⟨⟨⟨PUnit.unit, q8 (q20.run (q31.run i))⟩, q2 (q5.run (q20.run (q31.run i)))⟩, q10 (q20.run (q31.run i))⟩, q6 (q20.run (q31.run i))⟩, q21 (q31.run i)⟩, q32 i⟩) q41 q47 :); (Transfer.doneBase q31.stage _ q48 :) :);
                     (Transfer.discharge _ _ q23 _ _ q30 q49 :) :); (Transfer.discharge _ _ q23 _ _ q19 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q51 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ q7 q53 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q55 :)
                   exact Transfer.doneClose _ _ q57))⟩

end

section
local notation "A" => (P ⟶ᵢ Q ⟶ᵢ k.mat I I)

instance : Zero A := ⟨(Transfer.Prog.read ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => 0) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) (Arr P (Arr Q (mat k I I))) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 Q q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                             (Type _)) _ Q _ q4 q10 q5 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q26 := (fun
                             (q6 : ShelfModel.Sample → Type _) (q7 : Rep q1 I q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 q11 q7 :); have q15 := (Transfer.Prog.models_push _
                             (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 q15 q7 :);
                             have q24 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 k q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q8 q12 q9 :);
                             have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q8 q16 q9 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :);
                             have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 i) (q6 i) (q8 i).K) q14 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (Arr Q (mat k I I)) _ (fun i => q4 i → Matrix (q6 i) (q6 i) (q8 i).K) q10 q20 :);
                             have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
                             ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (fun ρ => 0) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
                             ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) (Arr P (Arr Q (mat k I I))) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩, q8 i⟩) q13 q22 :);
                             (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q26 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q30 :)
                           exact Transfer.doneClose _ _ q32)))⟩
instance : One A := ⟨(Transfer.Prog.read ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) (Arr P (Arr Q (mat k I I))) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 Q q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                            (Type _)) _ Q _ q4 q10 q5 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q26 := (fun
                            (q6 : ShelfModel.Sample → Type _) (q7 : Rep q1 I q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 q11 q7 :); have q15 := (Transfer.Prog.models_push _
                            (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 q15 q7 :);
                            have q24 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 k q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q8 q12 q9 :);
                            have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q8 q16 q9 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :);
                            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 i) (q6 i) (q8 i).K) q14 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (Arr Q (mat k I I)) _ (fun i => q4 i → Matrix (q6 i) (q6 i) (q8 i).K) q10 q20 :);
                            have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
                            ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) (fun ρ => 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
                            ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) (Arr P (Arr Q (mat k I I))) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩, q8 i⟩) q13 q22 :);
                            (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q26 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q30 :)
                          exact Transfer.doneClose _ _ q32)))⟩
instance : Add A := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)
  (delta% ρ.2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)
  (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) x) y) (Arr P (Arr Q (mat k I I))) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     let q18 := Arr Q (mat k I I)
                                     let q24 := Arr P q18
                                     have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q60 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 Q q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ Q _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q58 := (fun (q6 : ShelfModel.Sample → Type _) (q7 : Rep q1 I q6) => have q12 := (Transfer.Prog.models_push _
                                       (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ I _ q6 q12 q7 :); have q56 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 k q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ q8 q13 q9 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 i) (q6 i) (q8 i).K) q11 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q18 _ (fun i => q4 i → Matrix (q6 i) (q6 i) (q8 i).K) q10 q17 :); have q20 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q55 := (fun (q21 : Reidx q1) (q22 : (i : ShelfModel.Sample) → q2 (q21.run i) → q4 (q21.run i) → Matrix (q6 (q21.run i)) (q6 (q21.run i)) (q8 (q21.run i)).K)
                                       (q23 : Rep q21.stage x q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q21.run i)) (@Transfer.Prog.models_empty q21.stage)
                                       (Rep.reidx q3 q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q21.run i)) (@Transfer.Prog.models_empty q21.stage)
                                       (Rep.reidx q5 q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run i)) (@Transfer.Prog.models_empty q21.stage)
                                       (Rep.reidx q7 q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run i)) q27 (Rep.reidx q7 q21) :);
                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q8 (q21.run i)) q28 (Rep.reidx q9 q21) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 (q21.run i)) (q6 (q21.run i)) (q8
                                       (q21.run i)).K) q26 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q18 _
                                       (fun i => q4 (q21.run i) → Matrix (q6 (q21.run i)) (q6 (q21.run i)) (q8 (q21.run i)).K) q25 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q54 := (fun
                                       (q35 : Reidx q21.stage) (q36 : (i : ShelfModel.Sample) → q2 (q21.run (q35.run i)) → q4 (q21.run (q35.run i)) → Matrix (q6 (q21.run (q35.run i))) (q6 (q21.run (q35.run i))) (q8 (q21.run (q35.run i))).K)
                                       (q37 : Rep q35.stage y q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q21.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage)
                                       (Rep.reidx (Rep.reidx q3 q21) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q21.run (q35.run i))) q38 (Rep.reidx
                                       (Rep.reidx q5 q21) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run (q35.run i))) q39 (Rep.reidx (Rep.reidx q7 q21) q35) :);
                                       have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q8 (q21.run (q35.run i))) q40 (Rep.reidx (Rep.reidx q9 q21) q35) :);
                                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q24 _ x _ (fun i => q22 (q35.run i)) q41 (@Rep.reidx _ q24 _ x q22 q23 q35) :);
                                       have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q24 _ y _ q36 q42 q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q21.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q5 q21) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q7 q21) q35) :); have q46 := (Transfer.Prog.models_push _
                                       (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run (q35.run i))) q45 (Rep.reidx (Rep.reidx q7 q21) q35) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ (fun i => q8 (q21.run (q35.run i))) q46 (Rep.reidx (Rep.reidx q9 q21) q35) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q47 :);
                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 (q21.run (q35.run i))) (q6 (q21.run (q35.run i))) (q8 (q21.run
                                       (q35.run i))).K) q44 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ q18 _ (fun i => q4 (q21.run (q35.run i)) → Matrix (q6 (q21.run (q35.run i))) (q6 (q21.run (q35.run i))) (q8 (q21.run (q35.run i))).K) q38 q50 :); have q52 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q35.stage
                                       ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K))
                                       (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                                       ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ =>
                                       ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q24 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
                                       ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q24 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
                                       ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) x) y) q24 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q21.run (q35.run i))⟩, q4 (q21.run
                                       (q35.run i))⟩, q6 (q21.run (q35.run i))⟩, q8 (q21.run (q35.run i))⟩, q22 (q35.run i)⟩, q36 i⟩) q43 q52 :); (Transfer.doneBase q35.stage _ q53 :) :); (Transfer.discharge _ _ q24 _ _ q34 q54 :) :);
                                       (Transfer.discharge _ _ q24 _ _ q20 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _)
                                       (Type _)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q62 :)
                                     exact Transfer.doneClose _ _ q64))⟩
instance : Sub A := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)
  (delta% ρ.2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)
  (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) x) y) (Arr P (Arr Q (mat k I I))) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     let q18 := Arr Q (mat k I I)
                                     let q24 := Arr P q18
                                     have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q60 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 Q q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ Q _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q58 := (fun (q6 : ShelfModel.Sample → Type _) (q7 : Rep q1 I q6) => have q12 := (Transfer.Prog.models_push _
                                       (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ I _ q6 q12 q7 :); have q56 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 k q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ q8 q13 q9 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 i) (q6 i) (q8 i).K) q11 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q18 _ (fun i => q4 i → Matrix (q6 i) (q6 i) (q8 i).K) q10 q17 :); have q20 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q55 := (fun (q21 : Reidx q1) (q22 : (i : ShelfModel.Sample) → q2 (q21.run i) → q4 (q21.run i) → Matrix (q6 (q21.run i)) (q6 (q21.run i)) (q8 (q21.run i)).K)
                                       (q23 : Rep q21.stage x q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q21.run i)) (@Transfer.Prog.models_empty q21.stage)
                                       (Rep.reidx q3 q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q21.run i)) (@Transfer.Prog.models_empty q21.stage)
                                       (Rep.reidx q5 q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run i)) (@Transfer.Prog.models_empty q21.stage)
                                       (Rep.reidx q7 q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run i)) q27 (Rep.reidx q7 q21) :);
                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q8 (q21.run i)) q28 (Rep.reidx q9 q21) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 (q21.run i)) (q6 (q21.run i)) (q8
                                       (q21.run i)).K) q26 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q18 _
                                       (fun i => q4 (q21.run i) → Matrix (q6 (q21.run i)) (q6 (q21.run i)) (q8 (q21.run i)).K) q25 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q54 := (fun
                                       (q35 : Reidx q21.stage) (q36 : (i : ShelfModel.Sample) → q2 (q21.run (q35.run i)) → q4 (q21.run (q35.run i)) → Matrix (q6 (q21.run (q35.run i))) (q6 (q21.run (q35.run i))) (q8 (q21.run (q35.run i))).K)
                                       (q37 : Rep q35.stage y q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q21.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage)
                                       (Rep.reidx (Rep.reidx q3 q21) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q21.run (q35.run i))) q38 (Rep.reidx
                                       (Rep.reidx q5 q21) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run (q35.run i))) q39 (Rep.reidx (Rep.reidx q7 q21) q35) :);
                                       have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q8 (q21.run (q35.run i))) q40 (Rep.reidx (Rep.reidx q9 q21) q35) :);
                                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q24 _ x _ (fun i => q22 (q35.run i)) q41 (@Rep.reidx _ q24 _ x q22 q23 q35) :);
                                       have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q24 _ y _ q36 q42 q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q21.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q5 q21) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q7 q21) q35) :); have q46 := (Transfer.Prog.models_push _
                                       (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q21.run (q35.run i))) q45 (Rep.reidx (Rep.reidx q7 q21) q35) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ (fun i => q8 (q21.run (q35.run i))) q46 (Rep.reidx (Rep.reidx q9 q21) q35) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q47 :);
                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 (q21.run (q35.run i))) (q6 (q21.run (q35.run i))) (q8 (q21.run
                                       (q35.run i))).K) q44 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ q18 _ (fun i => q4 (q21.run (q35.run i)) → Matrix (q6 (q21.run (q35.run i))) (q6 (q21.run (q35.run i))) (q8 (q21.run (q35.run i))).K) q38 q50 :); have q52 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q35.stage
                                       ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K))
                                       (fun ρ => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push
                                       ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ =>
                                       ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q24 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
                                       ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q24 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
                                       ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) x) y) q24 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q21.run (q35.run i))⟩, q4 (q21.run
                                       (q35.run i))⟩, q6 (q21.run (q35.run i))⟩, q8 (q21.run (q35.run i))⟩, q22 (q35.run i)⟩, q36 i⟩) q43 q52 :); (Transfer.doneBase q35.stage _ q53 :) :); (Transfer.discharge _ _ q24 _ _ q34 q54 :) :);
                                       (Transfer.discharge _ _ q24 _ _ q20 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _)
                                       (Type _)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q62 :)
                                     exact Transfer.doneClose _ _ q64))⟩
instance : Neg A := ⟨fun x => Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) x) (Arr P (Arr Q (mat k I I))) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   let q23 := Arr P (Arr Q (mat k I I))
                                   have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                     (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 Q q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                     (GermKit.U.standard (Type _)) _ Q _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q42 := (fun (q6 : ShelfModel.Sample → Type _) (q7 : Rep q1 I q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type _) (GermKit.U.standard (Type _)) _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q6 q12 q7 :);
                                     have q40 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 k q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q8 q13 q9 :);
                                     have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _
                                     (fun i => Matrix (q6 i) (q6 i) (q8 i).K) q11 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                     (GermKit.U.standard (Type _)) _ (Arr Q (mat k I I)) _ (fun i => q4 i → Matrix (q6 i) (q6 i) (q8 i).K) q10 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
                                     have q39 := (fun (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → q2 (q20.run i) → q4 (q20.run i) → Matrix (q6 (q20.run i)) (q6 (q20.run i)) (q8 (q20.run i)).K) (q22 : Rep q20.stage x q21) =>
                                     have q24 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q3 q20) :);
                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q20.run i)) q24 (Rep.reidx q5 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q20.run i)) q25 (Rep.reidx q7 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q8
                                     (q20.run i)) q26 (Rep.reidx q9 q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q23 _ x _ q21 q27 q22 :);
                                     have q29 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q4 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q5 q20) :);
                                     have q30 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q7 q20) :);
                                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q6 (q20.run i)) q30 (Rep.reidx q7 q20) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                     StationField) (fixed StationField) _ k _ (fun i => q8 (q20.run i)) q31 (Rep.reidx q9 q20) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :);
                                     have q34 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q6 (q20.run i)) (q6 (q20.run i)) (q8 (q20.run i)).K) q29 q33 :);
                                     have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (Arr Q (mat k I I)) _ (fun i => q4
                                     (q20.run i) → Matrix (q6 (q20.run i)) (q6 (q20.run i)) (q8 (q20.run i)).K) q24 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                                     have q38 := (@Transfer.Prog.fits q20.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ =>
                                     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => -ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
                                     ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q23 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
                                     ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) x) q23 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q20.run i)⟩, q4 (q20.run i)⟩, q6 (q20.run i)⟩, q8
                                     (q20.run i)⟩, q21 i⟩) q28 q37 :); (Transfer.doneBase q20.stage _ q38 :) :); (Transfer.discharge _ _ q23 _ _ q19 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                     (Type 1) StationField) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _)
                                     (Type _)) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q46 :)
                                   exact Transfer.doneClose _ _ q48))⟩
instance : SMul k.K A := ⟨fun x y => Transfer.Prog.read
  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) • (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _)
  (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (K k) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  StationField) (fixed StationField) Transfer.Prog.empty k) P) Q) I) x) y) (Arr P (Arr Q (mat k I I))) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          let q27 := Arr P (Arr Q (mat k I I))
                                          have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                            (q4.run i)).K) => let q7 := (q4.stage :); fun (q6 : Rep q7 x q5) => have q50 := (fun (q8 : ShelfModel.Sample → Type _) (q9 : Rep q7 P q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Type _) (GermKit.U.standard (Type _)) _ P _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q48 := (fun (q10 : ShelfModel.Sample → Type _) (q11 : Rep q7 Q q10) =>
                                            have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ q10 (@Transfer.Prog.models_empty q7) q11 :); have q46 := (fun (q12 : ShelfModel.Sample → Type _)
                                            (q13 : Rep q7 I q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q12 (@Transfer.Prog.models_empty q7) q13 :);
                                            have q17 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q12 q16 q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                            (fixed StationField) _ k _ (fun i => q2 (q4.run i)) q17 (Rep.reidx q3 q4) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :);
                                            have q20 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q12 i) (q12 i) (q2 (q4.run i)).K) q15 q19 :);
                                            have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (Arr Q (mat k I I)) _
                                            (fun i => q10 i → Matrix (q12 i) (q12 i) (q2 (q4.run i)).K) q14 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q45 := (fun (q24 : Reidx q7)
                                            (q25 : (i : ShelfModel.Sample) → q8 (q24.run i) → q10 (q24.run i) → Matrix (q12 (q24.run i)) (q12 (q24.run i)) (q2 (q4.run (q24.run i))).K) (q26 : Rep q24.stage y q25) =>
                                            have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
                                            (Rep.reidx q3 q4) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q24.run i)) q28 (Rep.reidx q9 q24) :);
                                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q10 (q24.run i)) q29 (Rep.reidx q11 q24) :); have q31 := (Transfer.Prog.models_push _
                                            (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q12 (q24.run i)) q30 (Rep.reidx q13 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ x _ (fun i =>
                                            q5 (q24.run i)) q31 (Rep.reidx q6 q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K) q27 _ y _ q25 q32 q26 :);
                                            have q34 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q9 q24) :);
                                            have q35 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q10 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q11 q24) :);
                                            have q36 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q12 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q13 q24) :);
                                            have q37 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q12 (q24.run i)) q36 (Rep.reidx q13 q24) :); have q38 := (Transfer.Prog.models_push _
                                            (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q24.run i))) q37 (Rep.reidx (Rep.reidx q3 q4) q24) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q12 (q24.run i)) (q12
                                            (q24.run i)) (q2 (q4.run (q24.run i))).K) q35 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                            (GermKit.U.standard (Type _)) _ (Arr Q (mat k I I)) _ (fun i => q10 (q24.run i) → Matrix (q12 (q24.run i)) (q12 (q24.run i)) (q2 (q4.run (q24.run i))).K) q34 q41 :);
                                            have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (@Transfer.Prog.fits q24.stage
                                            ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × ρ.1.1.1.2.K) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ =>
                                            ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.push
                                            ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × ρ.1.1.1.2.K) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K) q27 (Transfer.Prog.push
                                            ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) (fun ρ => ρ.1.1.1.2.K) (K k) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _)
                                            (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push
                                            ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                            (fixed StationField) Transfer.Prog.empty k) P) Q) I) x) y) q27 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q24.run i))⟩, q8 (q24.run i)⟩, q10 (q24.run i)⟩, q12 (q24.run i)⟩, q5
                                            (q24.run i)⟩, q25 i⟩) q33 q43 :); (Transfer.doneBase q24.stage _ q44 :) :); (Transfer.discharge _ _ q27 _ _ q23 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type _)
                                            (Type _)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type _) (Type _)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type _) (Type _)) q50 :) :);
                                            have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            ρ.2.K) _ _ q53 :); (@Transfer.discharge.{0} q1 (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (GermKit.U.standard (Type _)) I) (GermKit.U.standard (Type _)) Q)
                                            (GermKit.U.standard (Type _)) P) (Transfer.Prog.Fits
                                            ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × ρ.1.1.1.2.K) × (ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ =>
                                            ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.push
                                            ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × ρ.1.1.1.2.K) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K) q27 (Transfer.Prog.push
                                            ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) (fun ρ => ρ.1.1.1.2.K) (K k) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _)
                                            (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push
                                            ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                            (fixed StationField) Transfer.Prog.empty k) P) Q) I) x) y) q27) (K k) x (fun i => (q2 i).K) q54 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q56 :)
                                          exact Transfer.doneClose _ _ q58))⟩
instance [h : HFinite I] : Mul A :=
  ⟨fun x y => @Transfer.Prog.read ((ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite
                                                 (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun
    (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite
                       (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2).K)) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K)) => @HMul.hMul
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (@instHMul
    ((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (@Pi.instMul (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (fun a =>
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun (i : (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) => @Pi.instMul (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (fun a =>
    Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun
    (x12 : (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) => @Matrix.instMulOfFintypeOfAddCommMonoid (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K
    (@Fintype.ofFinite (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact @Subtype.property ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ =>
                     Finite ρ.1.2) hpb0.fst.fst))) : ∀ (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K)), Finite (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) ρ)) _ _)))) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) (fun (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K)) => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (Arr P (Arr Q (mat k I I))) (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (Arr P (Arr Q (mat k I I))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) => Finite (delta% (delta% ρ.1).2)) (HFinite I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) h) x) y) (Arr P (Arr Q (mat k I I))) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   let q14 := fixed StationField
                   let q23 := Arr Q (mat k I I)
                   let q29 := Arr P q23
                   have q70 := @Subtype.property ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ => Finite ρ.fst.snd)
                   have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :);
                     have q71 : (∀ (q5 : Reidx q1), (∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) → @Transfer.Need q5.stage (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std StationField) k) (std
                       (Type _)) Q) (std (Type _)) P) (@Transfer.Prog.Fits
                       ((ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.fst.snd }) × (ρ.val.fst.fst.fst.snd → ρ.val.fst.fst.snd → Matrix ρ.val.fst.snd ρ.val.fst.snd ρ.val.snd.K)) × (ρ.fst.val.fst.fst.fst.snd → ρ.fst.val.fst.fst.snd → Matrix ρ.fst.val.fst.snd ρ.fst.val.fst.snd ρ.fst.val.snd.K))
                       (fun ρ => ρ.fst.fst.val.fst.fst.fst.snd → ρ.fst.fst.val.fst.fst.snd → Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K) (fun
                       (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.fst.snd }) × (ρ.val.fst.fst.fst.snd → ρ.val.fst.fst.snd → Matrix ρ.val.fst.snd ρ.val.fst.snd ρ.val.snd.K)) × (ρ.fst.val.fst.fst.fst.snd → ρ.fst.val.fst.fst.snd → Matrix ρ.fst.val.fst.snd ρ.fst.val.fst.snd ρ.fst.val.snd.K)) =>
                       @HMul.hMul (ρ.fst.fst.val.fst.fst.fst.snd → ρ.fst.fst.val.fst.fst.snd → Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K)
                       (ρ.fst.fst.val.fst.fst.fst.snd → ρ.fst.fst.val.fst.fst.snd → Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K)
                       (ρ.fst.fst.val.fst.fst.fst.snd → ρ.fst.fst.val.fst.fst.snd → Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K) (@instHMul
                       (ρ.fst.fst.val.fst.fst.fst.snd → ρ.fst.fst.val.fst.fst.snd → Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K) (@Pi.instMul ρ.fst.fst.val.fst.fst.fst.snd (fun a =>
                       ρ.fst.fst.val.fst.fst.snd → Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K) (fun (i : ρ.fst.fst.val.fst.fst.fst.snd) => @Pi.instMul ρ.fst.fst.val.fst.fst.snd (fun a =>
                       Matrix ρ.fst.fst.val.fst.snd ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K) (fun (x13 : ρ.fst.fst.val.fst.fst.snd) => @Matrix.instMulOfFintypeOfAddCommMonoid ρ.fst.fst.val.fst.snd ρ.fst.fst.val.snd.K
                       (@Fintype.ofFinite ρ.fst.fst.val.fst.snd (q70 ρ.fst.fst)) _ _)))) ρ.fst.snd ρ.snd) (Transfer.Prog.push
                       ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.fst.snd }) × (ρ.val.fst.fst.fst.snd → ρ.val.fst.fst.snd → Matrix ρ.val.fst.snd ρ.val.fst.snd ρ.val.snd.K)) (fun
                       (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.fst.snd }) × (ρ.val.fst.fst.fst.snd → ρ.val.fst.fst.snd → Matrix ρ.val.fst.snd ρ.val.fst.snd ρ.val.snd.K)) =>
                       ρ.fst.val.fst.fst.fst.snd → ρ.fst.val.fst.fst.snd → Matrix ρ.fst.val.fst.snd ρ.fst.val.fst.snd ρ.fst.val.snd.K) q29
                       (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.fst.snd } (fun
                       (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.fst.snd }) => ρ.val.fst.fst.fst.snd → ρ.val.fst.fst.snd → Matrix ρ.val.fst.snd ρ.val.fst.snd ρ.val.snd.K) q29
                       (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) => Finite ρ.fst.snd)
                       (HFinite I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) => StationField) q14 (Transfer.Prog.push
                       ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun
                       (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard
                       (Type _)) Transfer.Prog.empty P) Q) I) k) h) x) y) q29)) := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => let q7 := (q5.stage :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q7) (Rep.reidx q3 q5) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _
                     (fun i => q2 (q5.run i)) q17 (Rep.reidx q3 q5) :); have q68 := (fun (q8 : ShelfModel.Sample → Type _) (q9 : Rep q7 P q8) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                     (Type _)) _ P _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q66 := (fun (q10 : ShelfModel.Sample → Type _) (q11 : Rep q7 Q q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                     (Type _)) _ Q _ q10 (@Transfer.Prog.models_empty q7) q11 :); have q64 := (fun (q12 : ShelfModel.Sample → StationField) (q13 : Rep q7 k q12) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                     StationField) q14 _ k _ q12 q18 q13 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                     (Type _)) _ (mat k I I) _ (fun i => Matrix (q2 (q5.run i)) (q2 (q5.run i)) (q12 i).K) q16 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _
                     (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q23 _ (fun i => q10 i → Matrix (q2 (q5.run i)) (q2 (q5.run i)) (q12 i).K) q15 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                     have q63 := (fun (q26 : Reidx q7) (q27 : (i : ShelfModel.Sample) → q8 (q26.run i) → q10 (q26.run i) → Matrix (q2 (q5.run (q26.run i))) (q2 (q5.run (q26.run i))) (q12 (q26.run i)).K) (q28 : Rep q26.stage x q27) =>
                     have q30 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q9 q26) :);
                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q10 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q11 q26) :);
                     have q32 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q5) q26) :);
                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q3 q5) q26) :); have q34 := (Transfer.Prog.models_push _
                     (fun ρ => StationField) q14 _ k _ (fun i => q12 (q26.run i)) q33 (Rep.reidx q13 q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :);
                     have q36 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (mat k I I) _ (fun i => Matrix (q2 (q5.run (q26.run i))) (q2 (q5.run (q26.run i))) (q12 (q26.run i)).K) q31 q35 :);
                     have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q23 _ (fun i => q10 (q26.run i) → Matrix (q2
                     (q5.run (q26.run i))) (q2 (q5.run (q26.run i))) (q12 (q26.run i)).K) q30 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q62 := (fun (q40 : Reidx q26.stage)
                     (q41 : (i : ShelfModel.Sample) → q8 (q26.run (q40.run i)) → q10 (q26.run (q40.run i)) → Matrix (q2 (q5.run (q26.run (q40.run i)))) (q2 (q5.run (q26.run (q40.run i)))) (q12 (q26.run (q40.run i))).K)
                     (q42 : Rep q40.stage y q41) => have q44 := (fun (q43 : ShelfModel.Sample) => q6 (q26.run (q40.run q43)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q8
                     (q26.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q9 q26) q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q10 (q26.run
                     (q40.run i))) q45 (Rep.reidx (Rep.reidx q11 q26) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q26.run (q40.run i)))) q46 (Rep.reidx
                     (Rep.reidx (Rep.reidx q3 q5) q26) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q14 _ k _ (fun i => q12 (q26.run (q40.run i))) q47 (Rep.reidx (Rep.reidx q13 q26) q40) :);
                     have q49 := (@Transfer.Prog.models_assumeProof q40.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
                     ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun ρ => StationField) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push
                     ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) h (fun i => ⟨⟨⟨⟨PUnit.unit, q8
                     (q26.run (q40.run i))⟩, q10 (q26.run (q40.run i))⟩, q2 (q5.run (q26.run (q40.run i)))⟩, q12 (q26.run (q40.run i))⟩) q44 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q29 _ x _ (fun i => q27 (q40.run i)) q49 (@Rep.reidx _ q29 _ x q27 q28 q40) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q29 _ y _ q41 q50 q42 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ Q _ (fun i => q10 (q26.run
                     (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q11 q26) q40) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q26.run
                     (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q26) q40) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2
                     (q5.run (q26.run (q40.run i)))) q53 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q26) q40) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q14 _ k _ (fun i => q12 (q26.run (q40.run i))) q54 (Rep.reidx
                     (Rep.reidx q13 q26) q40) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _
                     (mat k I I) _ (fun i => Matrix (q2 (q5.run (q26.run (q40.run i)))) (q2 (q5.run (q26.run (q40.run i)))) (q12 (q26.run (q40.run i))).K) q52 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q23 _ (fun i => q10 (q26.run (q40.run i)) → Matrix (q2 (q5.run (q26.run (q40.run i)))) (q2 (q5.run
                     (q26.run (q40.run i)))) (q12 (q26.run (q40.run i))).K) q45 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (@Transfer.Prog.fits q40.stage
                     ((ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) × (ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K))
                     (fun ρ => ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun
                     (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) × (ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)) =>
                     @HMul.hMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
                     (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a =>
                     ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) => @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x13 : ρ.1.1.1.1.1.2) =>
                     @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2 ρ.1.1.2) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push
                     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun
                     (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) =>
                     ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q29 (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.1.2 } (fun
                     (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q29 (Transfer.Prog.assumeProof
                     ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) × StationField) => Finite ρ.1.2) (HFinite I) (Transfer.Prog.push
                     ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Type _) => StationField) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun
                     (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _))
                     (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty P) Q) I) k) h) x) y) q29 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q8 (q26.run (q40.run i))⟩, q10 (q26.run
                     (q40.run i))⟩, q2 (q5.run (q26.run (q40.run i)))⟩, q12 (q26.run (q40.run i))⟩, q6 (q26.run (q40.run i))⟩, q27 (q40.run i)⟩, q41 i⟩) q51 q60 :); (Transfer.doneBase q40.stage _ q61 :) :);
                     (Transfer.discharge _ _ q29 _ _ q39 q62 :) :); (Transfer.discharge _ _ q29 _ _ q25 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) StationField) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _
                     (@Transfer.tr_std q7 (Type _) (Type _)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type _) (Type _)) q68 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q71 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q72 :)
                   exact Transfer.doneClose _ _ q74))⟩

end

/-- Log-root local contribution. -/
def diff (p : HPrime) : ℝˢ := @Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) => @diffLog (delta% (delta% ρ.1).2).K _ (((fun hpb0 => (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   exact StationField.nf hpb0.fst.snd))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes), NumberField (delta% (delta% ρ.1).2).K) ρ) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) p) (fixed ℝ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                     (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Nat.Primes) hPrimes _ p _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => diffLog ρ.1.2.K ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q11 :)
                                   exact Transfer.doneClose _ _ q13))

/-- Integral at all places over p. -/
def IntegralAt (p : HPrime) {I J} (A : k.mat I J) :=
  Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun ρ => ∀ (v : FinEmb
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (i : (delta% (delta% (delta% ρ.1).1).2)) (j : (delta% (delta% ρ.1).2)), ‖DFunLike.coe v ((delta% ρ.2) i j)‖ ≤ 1)
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type _) × Type _) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (mat k I J) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type _) (GermKit.U.standard (Type _))
    (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) p) I) J) A)

set_option maxHeartbeats 4000000 in
/-- If the low branch is σ, this is the one at frequency p^e
times as high (for an unramified prime). -/
def asHigh {p : HPrime} (v : k.fin p) (e : ℕˢ) (σ : k.Gal) : k.Gal :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) × ℕ) × Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ)) (fun ρ =>
    Gal((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K/ℚ)) (fun ρ => frobeniusAt (delta% (delta% (delta% ρ.1).1).2) ^ (delta% (delta% ρ.1).2) * (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) × ℕ) (fun ρ => Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ)) (Gal k) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => FinEmb
    (delta% (delta% ρ.1).2).K (delta% ρ.2)) (fin k p) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty k) p) v) e) σ) (Gal k) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q29 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q7 :); have q28 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → FinEmb (q2 (q9.run i)).K (q4 (q9.run i))) (q11 : Rep q9.stage v q10) =>
         have q26 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage e q12) => have q24 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Gal((q2 (q9.run (q14.run i))).K/ℚ)) (q16 : Rep q14.stage σ q15) =>
         have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q9) q14) :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q9.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q5 q9) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.2.K ρ.2)
         (fin k p) _ v _ (fun i => q10 (q14.run i)) q18 (@Rep.reidx _ _ _ v q10 q11 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ (fun i => q12 (q14.run i)) q19 (Rep.reidx q13 q14) :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ)) (Gal k) _ σ _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q17 :); have q23 := (@Transfer.Prog.fits q14.stage
         ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb ρ.1.2.K ρ.2) × ℕ) × Gal(ρ.1.1.1.2.K/ℚ)) (fun ρ => Gal(ρ.1.1.1.1.2.K/ℚ)) ((fun ρ =>
         frobeniusAt ρ.1.1.2 ^ ρ.1.2 * ρ.2 : ((ρ : (ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb ρ.1.2.K ρ.2) × ℕ) × Gal(ρ.1.1.1.2.K/ℚ)) → Gal(ρ.1.1.1.1.2.K/ℚ))) :) (Transfer.Prog.push
         ((_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb ρ.1.2.K ρ.2) × ℕ) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ)) (Gal k) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × FinEmb ρ.1.2.K ρ.2)
         (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => FinEmb ρ.1.2.K ρ.2) (fin k p) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
         (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) p) v) e) σ) (Gal k) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q14.run i))⟩, q4 (q9.run (q14.run i))⟩, q10 (q14.run i)⟩, q12
         (q14.run i)⟩, q15 i⟩) q21 q22 :); (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.discharge _ _ (Gal k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q9))) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q26 :) :); (Transfer.discharge _ _ (fin k p) _ _ q8 q28 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q31 :)
       exact Transfer.doneClose _ _ q33))

end NF

namespace Params
variable (z : Params)

/-- Branch matrix family. -/
abbrev branch : NSA.Obj := Arr z.k.Gal z.mat

/-- Prime-local branch matrix family; may vary by embedding (entries still in the field). -/
abbrev localMat (p : HPrime) : NSA.Obj := Arr (z.k.fin p) z.branch

/-- Constant on all branches (vertical). -/
def vert (A : z.mat) : z.branch := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) (fun ρ => Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix
  (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ x => (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2)
  (delta% (delta% ρ.1).2).K) (mat z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty
  (delta% z.toAmbient.1)) (delta% z.toSettings.12)) A) (branch z) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ z.L _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q2 q6 q3 :); have q25 := (fun
                                          (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 q7 q5 :);
                                          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q8 :); have q24 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q10.run i)) (q2 (q10.run i))
                                          (q4 (q10.run i)).K) (q12 : Rep q10.stage A q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q10.run i))
                                          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q10.run i)) q13
                                          (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ A _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q10.run i)) q16 (Rep.reidx q3 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4
                                          (q10.run i)) q17 (Rep.reidx q5 q10) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i => Gal((q4 (q10.run i)).K/ℚ)) (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i =>
                                          Matrix (q2 (q10.run i)) (q2 (q10.run i)) (q4 (q10.run i)).K) q20 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q10.stage
                                          ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push
                                          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) A) (branch z) (fun i => ⟨⟨⟨PUnit.unit, q4 (q10.run i)⟩, q2 (q10.run i)⟩, q11 i⟩) q15 q22 :);
                                          (Transfer.doneBase q10.stage _ q23 :) :); (Transfer.discharge _ _ (mat z) _ _ q9 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q25 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                                        exact Transfer.doneClose _ _ q29))

/-- Same branch assignment at all worlds. -/
def atPrime (p : HPrime) (A : z.branch) : z.localMat p := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2)
  (delta% (delta% (delta% ρ.1).1).2).K)) (fun ρ => FinEmb (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% ρ.1).2)
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun ρ x => (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ =>
  Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (branch z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p)
  (delta% z.toSettings.12)) A) (localMat z p) (by
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q6 :);
                                                                 have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q7 :);
                                                                 have q41 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 z.L q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q4
                                                                 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q4 q9 q5 :);
                                                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                 Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q4 i) (q4 i)
                                                                 (q2 i).K) q8 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q40 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Gal((q2
                                                                 (q15.run i)).K/ℚ) → Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q2 (q15.run i)).K) (q17 : Rep q15.stage A q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q24 := (Transfer.Prog.models_push _
                                                                 (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
                                                                 have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                                 (Rep.reidx q5 q15) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q15.run i)) q28 (Rep.reidx q5 q15) :);
                                                                 have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) q29 (Rep.reidx q3 q15) :);
                                                                 have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i => Gal((q2 (q15.run i)).K/ℚ)) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q24) :);
                                                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q4 (q15.run i)) (q4 (q15.run i)) (q2
                                                                 (q15.run i)).K) q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q38 := (fun (q18 : ShelfModel.Sample → Nat.Primes)
                                                                 (q19 : Rep q15.stage p q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q18 q20 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q15.run i)) q21 (Rep.reidx q5 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) _ A _ q16 q22 q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes)
                                                                 (fixed Nat.Primes) _ p _ q18 q24 q19 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) _ (NF.fin z.k p) _ (fun i => FinEmb (q2 (q15.run i)).K (q18 i)) (@Transfer.Prog.models_empty q15.stage) q26 :);
                                                                 have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (branch z) _ (fun i => Gal((q2 (q15.run i)).K/ℚ) → Matrix (q4 (q15.run i)) (q4
                                                                 (q15.run i)) (q2 (q15.run i)).K) q27 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q15.stage
                                                                 ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ =>
                                                                 FinEmb ρ.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push
                                                                 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch z) (Transfer.Prog.push
                                                                 ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                                 Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.L) A) (localMat z p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                                                                 (q15.run i)⟩, q18 i⟩, q4 (q15.run i)⟩, q16 i⟩) q23 q36 :); (Transfer.doneBase q15.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q15.stage Type Nat.Primes) q38 :) :); (Transfer.discharge _ _ (branch z) _ _ q14 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                 (Type 1) Type) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q43 :)
                                                               exact Transfer.doneClose _ _ q45))

def scalar (c : z.k.K) : z.mat := c • 1

/-- Scalar p^e matrix. -/
def powMat (p : HPrime) (e : ℤˢ) : z.mat :=
  z.scalar (Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => Nat.cast (delta% (delta% ρ.1).2).val ^ (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) e) (NF.K z.k) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q16 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 e q4) => have q14 := (fun
                  (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 z.k q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                  have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 q8 q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q4 q9 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                  StationField) (fixed StationField) _ z.k _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q11 :); have q13 := (@Transfer.Prog.fits q1
                  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) ((fun ρ => Nat.cast ρ.1.2.val ^ ρ.2 : ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) → ρ.1.1.2.K)) :)
                  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
                  StationField) (fixed StationField) Transfer.Prog.empty z.k) p) e) (NF.K z.k) (fun i => ⟨⟨⟨PUnit.unit, q6 i⟩, q2 i⟩, q4 i⟩) q10 q12 :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                  (@Transfer.tr_std q1 (Type 1) StationField) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q18 :)
                exact Transfer.doneClose _ _ q20)))

/-- Price (signed) of iterative p-multiplication. -/
def fare (p : HPrime) (e : ℤˢ) : ℝˢ := e * p.log / (z.n : ℝˢ)

/-- Height and price are normalized by n. -/
def ht (A : z.mat) : ℝˢ := NF.ht A / z.n
/-- Matrix price (normalized scalar-clearance cost). -/
def price (A : z.mat) : ℝˢ := NF.price A / z.n
/-- Branch family height. -/
def htB (A : z.branch) : ℝˢ := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt
  ((delta% ρ.2) i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) (branch z) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) (delta% z.toSettings.12)) A) (fixed ℝ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                      (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q7 :); have q23 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 z.L q4) =>
                                      have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ z.L _ q4 q9 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 q10 q3 :); have q12 := (Transfer.Prog.rep_readType _
                                      (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q4 i) (q4 i) (q2 i).K) q8 q12 :);
                                      have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q22 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Gal((q2 (q15.run i)).K/ℚ) → Matrix (q4 (q15.run i)) (q4
                                      (q15.run i)) (q2 (q15.run i)).K) (q17 : Rep q15.stage A q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i))
                                      (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q15.run i)) q18
                                      (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) _ A _ q16 q19 q17 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ)
                                      (fun ρ => ⨆ i, rowHt (ρ.2 i)) _ (fixed ℝ) _ q20 (@Transfer.tr_std q15.stage Type ℝ) :); (Transfer.doneBase q15.stage _ q21 :) :); (Transfer.discharge _ _ (branch z) _ _ q14 q22 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q25 :)
                                    exact Transfer.doneClose _ _ q27)) / z.n
/-- Family price (single clearing scalar). -/
def priceB (A : z.branch) : ℝˢ := NF.total A / z.n

/-- Integral matrix. -/
def OK (A : z.mat) := NF.OK A
/-- Global integrality on each branch. -/
def OkB (A : z.branch) := ∀ σ, z.OK (A σ)
/-- Full rank. -/
def Full (A : z.mat) := NF.Full A

/-- Locally integral (each color at its own place). -/
def OkLocal {p : HPrime} (A : z.localMat p) :=
  Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (FinEmb (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix (delta% ρ.2)
    (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K)) (fun ρ => ∀ (v : FinEmb (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (σ : Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ))
    (i j : (delta% (delta% ρ.1).2)), ‖DFunLike.coe v (DFunLike.coe σ ((delta% ρ.2) v σ i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb (delta% (delta% (delta% ρ.1).1).2).K
    (delta% (delta% ρ.1).2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (localMat z p) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty
    (delta% z.toAmbient.1)) p) (delta% z.toSettings.12)) A)

/-- Moderate price. -/
def Cheap (A : z.mat) := z.d.Mod (z.price A)
/-- Moderate family price. -/
def CheapB (A : z.branch) := z.d.Mod (z.priceB A)

/-- Section arrow condition. -/
structure Pass (x y : ℝˢ) (A : z.mat) : Prop where
  left : z.Width x
  right : z.Width y
  ok : z.OK A
  covers : x + z.ht A ≤ₐ[z.sharp.v] y

theorem ht_nonneg (A : z.mat) : 0 ≤ z.ht A := by
  unfold ht
  apply div_nonneg _ (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast z.n
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                            (Tropic.Step.sign_cover _ _ q3)
                          have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                          exact Classical.byContradiction q8))
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K), 0 ≤ rowHt A from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := z.L
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 q6 q4) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q6 _ q4 q7 q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 q8 q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q9 :); have q26 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Matrix (q4 (q11.run i)) (q4 (q11.run i)) (q2 (q11.run i)).K) (q13 : Rep q11.stage A q12) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q4
        (q11.run i)) q15 (Rep.reidx q5 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q4 (q11.run i)) q16 (Rep.reidx q5 q11) :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k q6 q6) _ A _ q12 q17 q13 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 z.k q6 q6 A) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (NF.ht A) _ (fun i => rowHt (q12 i)) q14 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q24 := (fun (q22 : ShelfModel.Sample) => q0 (q2 (q11.run q22)) (q4 (q11.run q22)) (q12 q22) :);
        (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q21 q24) :) :); (Transfer.discharge _ _ (mat z) _ _ q10 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q29 :)
      exact Transfer.doneClose _ _ q31); clear A; intro capture capture A); exact rowHt_nonneg _

theorem price_nonneg (A : z.mat) : 0 ≤ z.price A :=
  div_nonneg (NF.price_nonneg _) (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Hy ℝ) := hnatCast z.n
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                                        (Tropic.Step.sign_cover _ _ q3)
                                      have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                      exact Classical.byContradiction q8))

theorem priceB_nonneg (A : z.branch) : 0 ≤ z.priceB A := by
  apply div_nonneg _ (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast z.n
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                            (Tropic.Step.sign_cover _ _ q3)
                          have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                          exact Classical.byContradiction q8))
  have i := z.finite
  (suffices q0 : ∀ (capture : Type), Finite capture → ∀ (capture_1 : StationField) (A : Gal(capture_1.K/ℚ) → Matrix capture capture capture_1.K), 0 ≤ commonPrice A from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.L
      let q10 := z.k
      let q11 := NF.Gal q10
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q40 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2
        (q6.run i)) q15 (Rep.reidx q3 q6) :); have q38 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q6.stage q10 q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ q8
        (@Transfer.Prog.models_empty q6.stage) q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i =>
        Gal((q8 i).K/ℚ)) (@Transfer.Prog.models_empty q6.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ q8 q16 q9 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q2 (q6.run i)) (q2 (q6.run i)) (q8 i).K) q14 q18 :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q37 := (fun (q21 : Reidx q6.stage) (q22 : (i : ShelfModel.Sample) → Gal((q8 (q21.run i)).K/ℚ) → Matrix (q2 (q6.run (q21.run i))) (q2 (q6.run
        (q21.run i))) (q8 (q21.run i)).K) (q23 : Rep q21.stage A q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℝ 0) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => q8 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q9 q21) :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Gal((q8 (q21.run i)).K/ℚ)) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _
        (fun i => q2 (q6.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q3 q6) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q21.run i))) q27 (Rep.reidx
        (Rep.reidx q3 q6) q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr q11 (NF.mat q10 q4 q4)) _ A _ q22 q28 q23 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.total._proof_1 q10 q4 q4 q11 A) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.total A) _ (fun i => commonPrice (q22 i)) q24 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q31 :); have q35 := (fun (q33 : ShelfModel.Sample) => q0 _ (q7 (q21.run q33)) (q8 (q21.run q33)) (q22 q33) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q32 q35) :) :); (Transfer.discharge _ _
        (branch z) _ _ q20 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) StationField) q38 :) :); (Transfer.dischargeProof _ _ _ i _ q5 q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); clear A i; intro capture i capture A)
  exact commonPrice_nonneg _

theorem htB_nonneg (A : z.branch) : 0 ≤ z.htB A := by
  apply div_nonneg _ (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast z.n
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                            (Tropic.Step.sign_cover _ _ q3)
                          have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                          exact Classical.byContradiction q8))
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K), 0 ≤ ⨆ i, rowHt (A i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      have q49 := fun (q23 : ShelfModel.Stage) => have q47 := (fun (q24 : ShelfModel.Sample → StationField) (q25 : Rep q23 q5 q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal q5) _ (fun i => Gal((q24 i).K/ℚ))
        (@Transfer.Prog.models_empty q23) q29 :); have q45 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 q9 q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q26 (@Transfer.Prog.models_empty q23) q27 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q26 q31 q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q24 q32 q25 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q26 i) (q26 i) (q24 i).K) q30 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q35 :); have q44 := (fun (q37 : Reidx q23) (q38 : (i : ShelfModel.Sample) → Gal((q24 (q37.run i)).K/ℚ) → Matrix (q26 (q37.run i)) (q26 (q37.run i)) (q24 (q37.run i)).K) (q39 : Rep q37.stage A q38) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q24 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q25 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ z.L _ (fun i => q26 (q37.run i)) q40 (Rep.reidx q27 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) _ A _ q38 q41 q39 :); have q43 := (Transfer.Prog.fits _
        (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) _ (fixed ℝ) _ q42 (@Transfer.tr_std q37.stage Type ℝ) :); (Transfer.doneBase q37.stage _ q43 :) :); (Transfer.discharge _ _ (branch z) _ _ q36 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23 (Type 1) Type) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) StationField) q47 :)
      let q54 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9) A
      have q55 := Transfer.doneClose _ _ q49
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal q5) _ (fun i => Gal((q2 i).K/ℚ))
        (@Transfer.Prog.models_empty q1) q11 :); have q63 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q13 q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q14 q3 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 i) (q6 i) (q2 i).K) q12 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q17 :); have q62 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → Gal((q2 (q19.run i)).K/ℚ) → Matrix (q6 (q19.run i)) (q6 (q19.run i)) (q2 (q19.run i)).K) (q21 : Rep q19.stage A q20) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℝ 0) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q3 q19) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q19.run i)) q50
        (Rep.reidx q7 q19) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) _ A _ q20 q51 q21 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q52 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) q54
        (fixed ℝ) q55) _ (fun i => ⨆ i_1, rowHt (q20 i i_1)) q22 q53 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :); have q60 := (fun (q58 : ShelfModel.Sample) => q0 (q2 (q19.run q58)) (q6 (q19.run q58))
        (q20 q58) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q57 q60) :) :); (Transfer.discharge _ _ (branch z) _ _ q18 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q65 :)
      exact Transfer.doneClose _ _ q67); clear A; intro capture capture A)
  exact Real.iSup_nonneg (fun _ => rowHt_nonneg _)

theorem price_le {A : z.mat} (h : z.OK A) : z.price A ≤ z.ht A := by
  apply div_le_div_of_nonneg_right _ (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast z.n
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                                            (Tropic.Step.sign_cover _ _ q3)
                                          have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                          exact Classical.byContradiction q8))
  (suffices q0 : ∀ (capture : StationField), ∀ (x5 : Type), ∀ {x6 : Matrix x5 x5 capture.K}, (Integral x6) → @LE.le ℝ Real.partialOrder.toLE (rowPrice x6) (rowHt x6) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q7 := z.L
      let q18 := NF.mat q4 q7 q7
      have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q37 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 q8 q6 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q36 := (fun (q12 : Reidx q1)
        (q13 : (i : ShelfModel.Sample) → Matrix (q5 (q12.run i)) (q5 (q12.run i)) (q2 (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2
        (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q15 (Rep.reidx q6 q12) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q18 _ A _ q13 q17 q14 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q19 :); have q35 := (fun (q21 : Reidx q12.stage) (q22 : ∀ (i : ShelfModel.Sample), Integral (q13
        (q21.run i))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q12.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q12) q21) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run (q21.run i))) q23 (Rep.reidx (Rep.reidx q6 q12) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q12.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q6 q12) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q18 _ A _ (fun i => q13 (q21.run i)) q25
        (@Rep.reidx _ _ _ A q13 q14 q21) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.price._proof_1 q4 q7 q7 A) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.price A) _ (fun i => rowPrice (q13
        (q21.run i))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q4 q7 q7 A) _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht A) _
        (fun i => rowHt (q13 (q21.run i))) q28 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 _ _ (q22 q32) :); (Transfer.doneBase q21.stage _
        (Transfer.finish _ _ q31 q33) :) :); (Transfer.dischargeProof _ _ _ h _ q20 q35 :) :); (Transfer.discharge _ _ (mat z) _ _ q11 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q39 :)
      exact Transfer.doneClose _ _ q41); clear A h; intro capture capture A h); exact h.rowPrice_le

theorem priceB_le {A : z.branch} (h : z.OkB A) : z.priceB A ≤ z.htB A := by
  apply div_le_div_of_nonneg_right _ (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast z.n
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _))
                                            (Tropic.Step.sign_cover _ _ q3)
                                          have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                          exact Classical.byContradiction q8))
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) {A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K}, (∀ (σ : Gal(capture.K/ℚ)), Integral (A σ)) → commonPrice A ≤ ⨆ i, rowHt (A i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      let q10 := NF.Gal q5
      let q39 := NF.mat q5 q9 q9
      have q79 := fun (q53 : ShelfModel.Stage) => have q77 := (fun (q54 : ShelfModel.Sample → StationField) (q55 : Rep q53 q5 q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q54
        (@Transfer.Prog.models_empty q53) q55 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q10 _ (fun i => Gal((q54 i).K/ℚ))
        (@Transfer.Prog.models_empty q53) q59 :); have q75 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q53 q9 q56) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q56 (@Transfer.Prog.models_empty q53) q57 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q56 q61 q57 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q54 q62 q55 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q56 i) (q56 i) (q54 i).K) q60 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q65 :); have q74 := (fun (q67 : Reidx q53) (q68 : (i : ShelfModel.Sample) → Gal((q54 (q67.run i)).K/ℚ) → Matrix (q56 (q67.run i)) (q56 (q67.run i)) (q54 (q67.run i)).K) (q69 : Rep q67.stage A q68) =>
        have q70 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q54 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q55 q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ z.L _ (fun i => q56 (q67.run i)) q70 (Rep.reidx q57 q67) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) _ A _ q68 q71 q69 :); have q73 := (Transfer.Prog.fits _
        (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) _ (fixed ℝ) _ q72 (@Transfer.tr_std q67.stage Type ℝ) :); (Transfer.doneBase q67.stage _ q73 :) :); (Transfer.discharge _ _ (branch z) _ _ q66 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q53 (Type 1) Type) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 1) StationField) q77 :)
      let q81 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9) A
      have q82 := Transfer.doneClose _ _ q79
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q10 _ (fun i => Gal((q2 i).K/ℚ))
        (@Transfer.Prog.models_empty q1) q12 :); have q90 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q14 q7 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q15 q3 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 i) (q6 i) (q2 i).K) q13 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q18 :); have q89 := (fun (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → Gal((q2 (q20.run i)).K/ℚ) → Matrix (q6 (q20.run i)) (q6 (q20.run i)) (q2 (q20.run i)).K) (q22 : Rep q20.stage A q21) => have q42 := (fun
        (q23 : Obj.El q10) (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → Gal((q2 (q20.run (q24.run i))).K/ℚ)) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i =>
        q2 (q20.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q20) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q20.run (q24.run i))) q27 (Rep.reidx
        (Rep.reidx q7 q20) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q20.run (q24.run i))) q28 (Rep.reidx (Rep.reidx q7 q20) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q9 _ (fun i => q6 (q20.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q7 q20) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q20.run
        (q24.run i))) q30 (Rep.reidx (Rep.reidx q7 q20) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q20.run (q24.run i))) q31 (Rep.reidx (Rep.reidx q3 q20) q24) :);
        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q10 _ (fun i => Gal((q2 (q20.run (q24.run i))).K/ℚ))
        (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 (q20.run (q24.run i))) (q6 (q20.run (q24.run i)))
        (q2 (q20.run (q24.run i))).K) q34 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q10 (mat z)) _ A _ (fun i => q21 (q24.run i)) q35 (@Rep.reidx _ _ _ A q21 q22 q24) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ q23 _ q25 q36 q26 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 (mat z) A q23) _ q37 :); have q40 := (@Transfer.Prog.models_push q24.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q39 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9) q9) (ieval A q23) (fun i => ⟨⟨⟨PUnit.unit, q2 (q20.run (q24.run i))⟩, q6 (q20.run
        (q24.run i))⟩, q6 (q20.run (q24.run i))⟩) (fun i => q21 (q24.run i) (q25 i)) q29 q38 :); (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q40 :) :); have q43 := (@Transfer.tr_all q20.stage q10 (fun i => Gal((q2
        (q20.run i)).K/ℚ)) (fun σ => OK z (ieval A σ)) (fun i σ => Integral (q21 i σ)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ _ q2 q3 q20))) q42 :); have q88 := (fun (q44 : Reidx q20.stage) (q45 : ∀ (i : ShelfModel.Sample) (σ : Gal((q2 (q20.run (q44.run i))).K/ℚ)), Integral (q21 (q44.run i) σ)) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q20.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q3 q20) q44) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q10 _ (fun i => Gal((q2 (q20.run (q44.run i))).K/ℚ)) q46 (@Transfer.Prog.rep_readType _ _ _ _ _ q46) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q20.run (q44.run i))) q47
        (Rep.reidx (Rep.reidx q7 q20) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q20.run (q44.run i))) q48 (Rep.reidx (Rep.reidx q7 q20) q44) :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr q10 q39) _ A _ (fun i => q21 (q44.run i)) q49 (@Rep.reidx _ _ _ A q21 q22 q44) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q5 q9 q9 q10 A) _ q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.total A) _ (fun i => commonPrice (q21 (q44.run i))) (@Transfer.Prog.models_empty q44.stage) q51 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q79) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q44.stage) (Rep.reidx
        (Rep.reidx q3 q20) q44)) (Rep.reidx (Rep.reidx q7 q20) q44)) (@Rep.reidx _ _ _ A q21 q22 q44)) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read
        ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) q81 (fixed ℝ) q82) _ (fun i => ⨆ i_1, rowHt (q21 (q44.run i) i_1)) q52 q80 :);
        have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q83 :); have q86 := (fun (q85 : ShelfModel.Sample) => q0 _ _ (q45 q85) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q84 q86) :) :);
        (Transfer.dischargeProof _ _ _ h _ q43 q88 :) :); (Transfer.discharge _ _ (branch z) _ _ q19 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q92 :)
      exact Transfer.doneClose _ _ q94); clear A h; intro capture capture A h)
  apply commonPrice_le
  intro i
  exact (h i).clear.mono <| le_ciSup (Set.finite_range (fun i => rowHt (A i))).bddAbove i

@[simp] theorem vert_apply (A : z.mat) (σ) : z.vert A σ = A := by (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (A : Matrix capture capture capture_1.K) (σ : Gal(capture_1.K/ℚ)), (fun x => A) σ = A from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q4 := GermKit.U.standard Type
                                                                      let q5 := z.L
                                                                      let q8 := fixed StationField
                                                                      let q9 := z.k
                                                                      let q17 := mat z
                                                                      let q21 := NF.Gal q9
                                                                      have q58 := fun (q30 : ShelfModel.Stage) => have q56 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 q5 q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type) q4 _ q5 _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q31 q35 q32 :); have q54 := (fun
                                                                        (q33 : ShelfModel.Sample → StationField) (q34 : Rep q30 q9 q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) q8 _ q9 _ q33 q36 q34 :);
                                                                        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q37 :); have q53 := (fun (q39 : Reidx q30) (q40 : (i : ShelfModel.Sample) → Matrix
                                                                        (q31 (q39.run i)) (q31 (q39.run i)) (q33 (q39.run i)).K) (q41 : Rep q39.stage A q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) q8 _ z.k _
                                                                        (fun i => q33 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q34 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ z.L _ (fun i =>
                                                                        q31 (q39.run i)) q42 (Rep.reidx q32 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) q17 _ A _ q40 q43 q41 :);
                                                                        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q31 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q32 q39) :);
                                                                        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q31 (q39.run i)) q45 (Rep.reidx q32 q39) :); have q47 := (Transfer.Prog.models_push _
                                                                        (fun ρ => StationField) q8 _ q9 _ (fun i => q33 (q39.run i)) q46 (Rep.reidx q34 q39) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q33 (q39.run i)).K/ℚ))
                                                                        (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ q9 _ _
                                                                        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q34 q39))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Matrix (q31 (q39.run i))
                                                                        (q31 (q39.run i)) (q33 (q39.run i)).K) q49 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
                                                                        have q52 := (@Transfer.Prog.fits q39.stage ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ =>
                                                                        Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
                                                                        Matrix ρ.2 ρ.2 ρ.1.2.K) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                        StationField) q8 Transfer.Prog.empty q9) q5) A) (branch z) (fun i => ⟨⟨⟨PUnit.unit, q33 (q39.run i)⟩, q31 (q39.run i)⟩, q40 i⟩) q44 q51 :);
                                                                        (Transfer.doneBase q39.stage _ q52 :) :); (Transfer.discharge _ _ q17 _ _ q38 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30
                                                                        (Type 1) StationField) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q56 :)
                                                                      have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 q10 q3 :); have q71 := (fun
                                                                        (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q9 q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q8 _ q9 _ q6 q11 q7 :);
                                                                        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q70 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Matrix
                                                                        (q2 (q14.run i)) (q2 (q14.run i)) (q6 (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q68 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → Gal((q6
                                                                        (q14.run (q18.run i))).K/ℚ)) (q20 : Rep q18.stage σ q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q8 _ q9 _ (fun i => q6 (q14.run
                                                                        (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q7 q14) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        Gal(ρ.2.K/ℚ)) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Gal((q6 (q14.run (q18.run i))).K/ℚ))
                                                                        (@Transfer.Prog.models_empty q18.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q14.run (q18.run i)))
                                                                        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q14) q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q14.run
                                                                        (q18.run i))) q25 (Rep.reidx (Rep.reidx q3 q14) q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q8 _ q9 _ (fun i => q6 (q14.run
                                                                        (q18.run i))) q26 (Rep.reidx (Rep.reidx q7 q14) q18) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :);
                                                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Matrix (q2 (q14.run (q18.run i))) (q2 (q14.run (q18.run i))) (q6 (q14.run
                                                                        (q18.run i))).K) q24 q28 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ (@Transfer.Prog.models_push _ _ _ q17 _ A _ _
                                                                        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                                                                        (Rep.reidx q7 q14) q18)) (Rep.reidx (Rep.reidx q3 q14) q18)) (@Rep.reidx _ q17 _ A q15 q16 q18)) :); have q60 := (@Transfer.Prog.models_push q18.stage
                                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q21 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q21) q17) (vert z A) (fun i => ⟨⟨PUnit.unit, Gal((q6 (q14.run (q18.run i))).K/ℚ)⟩, Matrix (q2
                                                                        (q14.run (q18.run i))) (q2 (q14.run (q18.run i))) (q6 (q14.run (q18.run i))).K⟩) (fun i x => q15 (q18.run i)) q29 q59 :); have q61 := (Transfer.Prog.models_push _
                                                                        (fun ρ => ρ.1.1.2) q21 _ σ _ q19 q60 q20 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 q17 (vert z A) σ) _ q61 :);
                                                                        have q63 := (Transfer.tr_eq _ _ (ieval (vert z A) σ) _ _ _ q62 (@Rep.reidx _ q17 _ A q15 q16 q18) :); have q66 := (fun (q64 : ShelfModel.Sample) => q0 (q2 (q14.run
                                                                        (q18.run q64))) (q6 (q14.run (q18.run q64))) (q15 (q18.run q64)) (q19 q64) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q63 q66) :) :);
                                                                        (Transfer.discharge _ _ q21 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q8 _ q9 _ _ (@Transfer.Prog.models_empty _)
                                                                        (@Rep.reidx q1 q8 _ _ q6 q7 q14))) q68 :) :); (Transfer.discharge _ _ q17 _ _ q13 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                        (Type 1) StationField) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q73 :)
                                                                      exact Transfer.doneClose _ _ q75); clear A σ; intro capture capture A σ); rfl
@[simp] theorem atPrime_apply (p) (A : z.branch) (v) : z.atPrime p A v = A := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (p : Nat.Primes) (A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K)
                                                                                    (v : FinEmb capture.K p), (fun x => A) v = A from (by
                                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                                     let q4 := fixed StationField
                                                                                     let q5 := z.k
                                                                                     let q8 := GermKit.U.standard Type
                                                                                     let q9 := z.L
                                                                                     let q14 := NF.Gal q5
                                                                                     let q25 := branch z
                                                                                     let q32 := NF.fin q5 p
                                                                                     have q89 := fun (q45 : ShelfModel.Stage) => have q87 := (fun (q46 : ShelfModel.Sample → StationField) (q47 : Rep q45 q5 q46) =>
                                                                                       have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q46 (@Transfer.Prog.models_empty q45) q47 :);
                                                                                       have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q14 _
                                                                                       (fun i => Gal((q46 i).K/ℚ)) (@Transfer.Prog.models_empty q45) q51 :); have q85 := (fun (q48 : ShelfModel.Sample → Type) (q49 : Rep q45 q9 q48) =>
                                                                                       have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q48 (@Transfer.Prog.models_empty q45) q49 :); have q54 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Type) q8 _ q9 _ q48 q53 q49 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q46 q54 q47 :);
                                                                                       have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                                                                                       (mat z) _ (fun i => Matrix (q48 i) (q48 i) (q46 i).K) q52 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
                                                                                       have q84 := (fun (q59 : Reidx q45) (q60 : (i : ShelfModel.Sample) → Gal((q46 (q59.run i)).K/ℚ) → Matrix (q48 (q59.run i)) (q48 (q59.run i)) (q46
                                                                                       (q59.run i)).K) (q61 : Rep q59.stage A q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q46 (q59.run i))
                                                                                       (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q47 q59) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q46
                                                                                       (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q47 q59) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i =>
                                                                                       q48 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q49 q59) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _
                                                                                       (fun i => q48 (q59.run i)) q72 (Rep.reidx q49 q59) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q46
                                                                                       (q59.run i)) q73 (Rep.reidx q47 q59) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q74 :);
                                                                                       have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q14 _ (fun i => Gal((q46 (q59.run i)).K/ℚ)) (@Transfer.Prog.models_empty q59.stage)
                                                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ q68) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q48
                                                                                       (q59.run i)) (q48 (q59.run i)) (q46 (q59.run i)).K) q76 q75 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :);
                                                                                       have q82 := (fun (q62 : ShelfModel.Sample → Nat.Primes) (q63 : Rep q59.stage p q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                       Nat.Primes) hPrimes _ p _ q62 q64 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q48 (q59.run i)) q65
                                                                                       (Rep.reidx q49 q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) q25 _ A _ q60 q66 q61 :);
                                                                                       have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q62 q68 q63 :); have q70 := (Transfer.Prog.rep_readType _
                                                                                       (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => FinEmb (q46 (q59.run i)).K
                                                                                       (q62 i)) (@Transfer.Prog.models_empty q59.stage) q70 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => Gal((q46
                                                                                       (q59.run i)).K/ℚ) → Matrix (q48 (q59.run i)) (q48 (q59.run i)) (q46 (q59.run i)).K) q71 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                       ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q59.stage
                                                                                       ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ =>
                                                                                       FinEmb ρ.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push
                                                                                       ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) q25 (Transfer.Prog.push
                                                                                       ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) q9) A) (localMat z p) (fun i => ⟨⟨⟨⟨PUnit.unit, q46
                                                                                       (q59.run i)⟩, q62 i⟩, q48 (q59.run i)⟩, q60 i⟩) q67 q80 :); (Transfer.doneBase q59.stage _ q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                       (@Transfer.tr_std q59.stage Type Nat.Primes) q82 :) :); (Transfer.discharge _ _ q25 _ _ q58 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                       (@Transfer.tr_std q45 (Type 1) Type) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 1) StationField) q87 :)
                                                                                     have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) =>
                                                                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                       have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q14 _
                                                                                       (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q13 :); have q107 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) =>
                                                                                       have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q17 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Type) q8 _ q9 _ q6 q16 q7 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q2 q17 q3 :);
                                                                                       have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                                                                                       (mat z) _ (fun i => Matrix (q6 i) (q6 i) (q2 i).K) q15 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
                                                                                       have q105 := (fun (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q1 p q10) => have q104 := (fun (q22 : Reidx q1)
                                                                                       (q23 : (i : ShelfModel.Sample) → Gal((q2 (q22.run i)).K/ℚ) → Matrix (q6 (q22.run i)) (q6 (q22.run i)) (q2 (q22.run i)).K) (q24 : Rep q22.stage A q23) =>
                                                                                       have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage)
                                                                                       (Rep.reidx q3 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q10 (q22.run i)) q26
                                                                                       (Rep.reidx q11 q22) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q27 :); have q103 := (fun (q29 : Reidx q22.stage)
                                                                                       (q30 : (i : ShelfModel.Sample) → FinEmb (q2 (q22.run (q29.run i))).K (q10 (q22.run (q29.run i)))) (q31 : Rep q29.stage v q30) =>
                                                                                       have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q22.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage)
                                                                                       (Rep.reidx (Rep.reidx q3 q22) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q10 (q22.run
                                                                                       (q29.run i))) q33 (Rep.reidx (Rep.reidx q11 q22) q29) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q34 :);
                                                                                       have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => FinEmb (q2 (q22.run (q29.run i))).K (q10 (q22.run (q29.run i))))
                                                                                       (@Transfer.Prog.models_empty q29.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q22.run (q29.run i)))
                                                                                       (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q7 q22) q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _
                                                                                       (fun i => q6 (q22.run (q29.run i))) q37 (Rep.reidx (Rep.reidx q7 q22) q29) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _
                                                                                       (fun i => q2 (q22.run (q29.run i))) q38 (Rep.reidx (Rep.reidx q3 q22) q29) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                       Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q14 _ (fun i => Gal((q2 (q22.run
                                                                                       (q29.run i))).K/ℚ)) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :); have q42 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q6 (q22.run (q29.run i))) (q6 (q22.run (q29.run i))) (q2 (q22.run (q29.run i))).K) q41 q40 :);
                                                                                       have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _
                                                                                       (fun i => Gal((q2 (q22.run (q29.run i))).K/ℚ) → Matrix (q6 (q22.run (q29.run i))) (q6 (q22.run (q29.run i))) (q2 (q22.run (q29.run i))).K) q36 q43 :);
                                                                                       have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q22.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage)
                                                                                       (Rep.reidx (Rep.reidx q3 q22) q29) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q10 (q22.run
                                                                                       (q29.run i))) q90 (Rep.reidx (Rep.reidx q11 q22) q29) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q22.run
                                                                                       (q29.run i))) q91 (Rep.reidx (Rep.reidx q7 q22) q29) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                       Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) q25 _ A _ (fun i => q23 (q29.run i)) q92 (Rep.reidx q24 q29) :);
                                                                                       have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q93 :); have q95 := (@Transfer.Prog.models_push q29.stage
                                                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q32 q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
                                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q32) q25) (atPrime z p A) (fun i => ⟨⟨PUnit.unit, FinEmb (q2 (q22.run
                                                                                       (q29.run i))).K (q10 (q22.run (q29.run i)))⟩, Gal((q2 (q22.run (q29.run i))).K/ℚ) → Matrix (q6 (q22.run (q29.run i))) (q6 (q22.run (q29.run i))) (q2
                                                                                       (q22.run (q29.run i))).K⟩) (fun i x => q23 (q29.run i)) q44 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q32 _ v _ q30 q95 q31 :);
                                                                                       have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q32 q25 (atPrime z p A) v) _ q96 :); have q98 := (Transfer.tr_eq _ _ (ieval
                                                                                       (atPrime z p A) v) _ _ _ q97 (Rep.reidx q24 q29) :); have q101 := (fun (q99 : ShelfModel.Sample) => q0 (q2 (q22.run (q29.run q99))) (q6 (q22.run
                                                                                       (q29.run q99))) (q10 (q22.run (q29.run q99))) (q23 (q29.run q99)) (q30 q99) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q98 q101) :) :);
                                                                                       (Transfer.discharge _ _ q32 _ _ q28 q103 :) :); (Transfer.discharge _ _ q25 _ _ q21 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                       (@Transfer.tr_std q1 Type Nat.Primes) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q107 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q109 :)
                                                                                     exact Transfer.doneClose _ _ q111); clear p A v; intro capture capture p A v); rfl

@[simp] theorem okB_vert (A : z.mat) : z.OkB (z.vert A) ↔ z.OK A := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K), (∀ (σ : Gal(capture.K/ℚ)), Integral ((fun x => A) σ)) ↔ Integral A from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      let q17 := mat z
      let q19 := NF.Gal q5
      have q60 := fun (q32 : ShelfModel.Stage) => have q58 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 q9 q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q33 (@Transfer.Prog.models_empty q32) q34 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q33 q37 q34 :); have q56 := (fun (q35 : ShelfModel.Sample → StationField) (q36 : Rep q32 q5 q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5 _ q35 q38 q36 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q39 :); have q55 := (fun (q41 : Reidx q32) (q42 : (i : ShelfModel.Sample) → Matrix (q33 (q41.run i)) (q33
        (q41.run i)) (q35 (q41.run i)).K) (q43 : Rep q41.stage A q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q35 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q36 q41) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q33 (q41.run i)) q44 (Rep.reidx q34 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) q17 _ A _ q42 q45 q43 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q33 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q34 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _
        (fun i => q33 (q41.run i)) q47 (Rep.reidx q34 q41) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q35 (q41.run i)) q48 (Rep.reidx q36 q41) :); have q50 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q19 _ (fun i => Gal((q35 (q41.run i)).K/ℚ)) (@Transfer.Prog.models_empty q41.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q36 q41))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _
        (fun i => Matrix (q33 (q41.run i)) (q33 (q41.run i)) (q35 (q41.run i)).K) q51 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q41.stage
        ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 ρ.1.2.K) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9) A) (branch z) (fun i => ⟨⟨⟨PUnit.unit, q35
        (q41.run i)⟩, q33 (q41.run i)⟩, q42 i⟩) q46 q53 :); (Transfer.doneBase q41.stage _ q54 :) :); (Transfer.discharge _ _ q17 _ _ q40 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) StationField) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q58 :)
      let q65 := NF.mat q5 q9 q9
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q81 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q10 q7 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q80 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run i))
        (q6 (q14.run i)) (q2 (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q68 := (fun (q18 : Obj.El q19) (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Gal((q2 (q14.run (q20.run i))).K/ℚ)) (q22 : Rep q20.stage q18 q21) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q14) q20) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q20.run i))) q23 (Rep.reidx (Rep.reidx q7 q14) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q20.run i))) q24 (Rep.reidx
        (Rep.reidx q7 q14) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q7 q14) q20) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run (q20.run i))) q26 (Rep.reidx (Rep.reidx q7 q14) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i =>
        q2 (q14.run (q20.run i))) q27 (Rep.reidx (Rep.reidx q3 q14) q20) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q19 _
        (fun i => Gal((q2 (q14.run (q20.run i))).K/ℚ)) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q17 _ (fun i => Matrix (q6 (q14.run
        (q20.run i))) (q6 (q14.run (q20.run i))) (q2 (q14.run (q20.run i))).K) q30 q29 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ (@Transfer.Prog.models_push _ _ _ q17 _ A _ _
        (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q14) q20)) (Rep.reidx (Rep.reidx q7 q14) q20))
        (@Rep.reidx _ q17 _ A q15 q16 q20)) :); have q62 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q19 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q19) q17) (vert z A) (fun i => ⟨⟨PUnit.unit, Gal((q2 (q14.run (q20.run i))).K/ℚ)⟩, Matrix (q6 (q14.run (q20.run i))) (q6 (q14.run (q20.run i))) (q2 (q14.run
        (q20.run i))).K⟩) (fun i x => q15 (q20.run i)) q31 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q19 _ q18 _ q21 q62 q22 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q19 q17
        (vert z A) q18) _ q63 :); have q66 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q65 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9) q9) (ieval
        (vert z A) q18) (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run i))⟩, q6 (q14.run (q20.run i))⟩, q6 (q14.run (q20.run i))⟩) (fun i => q15 (q20.run i)) q25 q64 :); (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q66 :) :);
        have q69 := (@Transfer.tr_all q14.stage q19 (fun i => Gal((q2 (q14.run i)).K/ℚ)) (fun σ => OK z (ieval (vert z A) σ)) (fun i σ => Integral (q15 i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q14))) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q70 (Rep.reidx q7 q14) :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q71 (Rep.reidx q7 q14) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q65 _ A _ q15 q72 q16 :); have q74 := (Transfer.Prog.tr_readProp _
        (fun ρ => Integral ρ.2) _ _ q73 :); have q75 := (Transfer.tr_iff (OkB z (vert z A)) (OK z A) _ _ q69 q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => q0 (q2 (q14.run q76)) (q6 (q14.run q76)) (q15 q76) :);
        (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q75 q78) :) :); (Transfer.discharge _ _ q17 _ _ q13 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q83 :)
      exact Transfer.doneClose _ _ q85); clear A; intro capture capture A); simp

@[simp] theorem priceB_vert (A : z.mat) : z.priceB (z.vert A) = z.price A := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K) (capture_2 : ℕ), (commonPrice fun (x : Gal(capture.K/ℚ)) => A) / Nat.cast capture_2 = rowPrice A / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      let q19 := NF.Gal q5
      let q20 : (Hy ℝ) := hnatCast z.n
      have q21 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total (vert z A)) q20
      have q54 := fun (q26 : ShelfModel.Stage) => have q52 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 q9 q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q27 q31 q28 :); have q50 := (fun (q29 : ShelfModel.Sample → StationField) (q30 : Rep q26 q5 q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5 _ q29 q32 q30 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q33 :); have q49 := (fun (q35 : Reidx q26) (q36 : (i : ShelfModel.Sample) → Matrix (q27 (q35.run i)) (q27
        (q35.run i)) (q29 (q35.run i)).K) (q37 : Rep q35.stage A q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q29 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q30 q35) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q27 (q35.run i)) q38 (Rep.reidx q28 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ A _ q36 q39 q37 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q27 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q28 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _
        (fun i => q27 (q35.run i)) q41 (Rep.reidx q28 q35) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q29 (q35.run i)) q42 (Rep.reidx q30 q35) :); have q44 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q19 _ (fun i => Gal((q29 (q35.run i)).K/ℚ)) (@Transfer.Prog.models_empty q35.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q30 q35))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _
        (fun i => Matrix (q27 (q35.run i)) (q27 (q35.run i)) (q29 (q35.run i)).K) q45 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q35.stage
        ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9) A) (branch z) (fun i => ⟨⟨⟨PUnit.unit, q29
        (q35.run i)⟩, q27 (q35.run i)⟩, q36 i⟩) q40 q47 :); (Transfer.doneBase q35.stage _ q48 :) :); (Transfer.discharge _ _ (mat z) _ _ q34 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26
        (Type 1) StationField) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q52 :)
      have q62 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.price A) q20
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q74 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q10 q7 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q73 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run i))
        (q6 (q14.run i)) (q2 (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q19 _ (fun i => Gal((q2 (q14.run i)).K/ℚ)) q22 (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _
        (fun i => q6 (q14.run i)) q23 (Rep.reidx q7 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q24 (Rep.reidx q7 q14) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q54) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q15 (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14)) (Rep.reidx q7 q14)) q16) :); have q56 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr q19
        (NF.mat q5 q9 q9)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q19) q9) q9) (vert z A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, Gal((q2 (q14.run i)).K/ℚ)⟩, q6
        (q14.run i)⟩, q6 (q14.run i)⟩) (fun i x => q15 i) q25 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q5 q9 q9 q19 (vert z A)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (NF.total (vert z A)) _ (fun (i : ShelfModel.Sample) => commonPrice fun (x : Gal((q2 (q14.run i)).K/ℚ)) => q15 i) (@Transfer.Prog.models_empty q14.stage) q57 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.price._proof_1 q5 q9 q9 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q15 (@Transfer.Prog.models_push _ _ _ q8 _ q9 _ _ (@Transfer.Prog.models_push _ _ _ q8 _ q9 _ _ q22 (Rep.reidx q7 q14)) (Rep.reidx q7 q14)) q16) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.price A) _ (fun i => rowPrice (q15 i)) (@Transfer.Prog.models_empty q14.stage) q63 :); have q71 := (fun (q17 : ShelfModel.Sample → ℕ)
        (q18 : Rep q14.stage z.n q17) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q17 (@Transfer.Prog.models_empty q14.stage) q18 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => Nat.cast (q17 i)) q58 q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q20 _ (fun i => Nat.cast (q17 i)) q64 q60 :); have q66 := (Transfer.tr_eq _ _ (priceB z (vert z A)) (price z A) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q61) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q65) :);
        have q69 := (fun (q67 : ShelfModel.Sample) => q0 (q2 (q14.run q67)) (q6 (q14.run q67)) (q15 q67) (q17 q67) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage Type ℕ) q71 :) :); (Transfer.discharge _ _ (mat z) _ _ q13 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q76 :)
      exact Transfer.doneClose _ _ q78); clear A; intro capture capture A capture); rw [commonPrice_const]

@[simp] theorem htB_vert (A : z.mat) : z.htB (z.vert A) = z.ht A := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 capture.K) (capture_2 : ℕ), (⨆ (i : Gal(capture.K/ℚ)), rowHt ((fun (x : Gal(capture.K/ℚ)) =>
     A) i)) / Nat.cast capture_2 = rowHt A / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.k
      let q8 := GermKit.U.standard Type
      let q9 := z.L
      let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) q9
      let q20 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) q19 (vert z A)
      have q47 := fun (q21 : ShelfModel.Stage) => have q45 := (fun (q22 : ShelfModel.Sample → StationField) (q23 : Rep q21 q5 q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal q5) _ (fun i => Gal((q22 i).K/ℚ))
        (@Transfer.Prog.models_empty q21) q27 :); have q43 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q21 q9 q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q24 (@Transfer.Prog.models_empty q21) q25 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q24 q29 q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q22 q30 q23 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _ (fun i => Matrix (q24 i) (q24 i) (q22 i).K) q28 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q33 :); have q42 := (fun (q35 : Reidx q21) (q36 : (i : ShelfModel.Sample) → Gal((q22 (q35.run i)).K/ℚ) → Matrix (q24 (q35.run i)) (q24 (q35.run i)) (q22 (q35.run i)).K) (q37 : Rep q35.stage (vert z A) q36) =>
        have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q22 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q23 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ z.L _ (fun i => q24 (q35.run i)) q38 (Rep.reidx q25 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) (branch z) _ (vert z A) _ q36 q39 q37 :);
        have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) _ (fixed ℝ) _ q40 (@Transfer.tr_std q35.stage Type ℝ) :); (Transfer.doneBase q35.stage _ q41 :) :); (Transfer.discharge _ _ (branch z) _ _ q34 q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) StationField) q45 :)
      have q48 := Transfer.doneClose _ _ q47
      let q49 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) q20 (fixed ℝ) q48
      let q50 : (Hy ℝ) := hnatCast z.n
      have q51 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q49 q50
      have q80 := fun (q52 : ShelfModel.Stage) => have q78 := (fun (q53 : ShelfModel.Sample → Type) (q54 : Rep q52 q9 q53) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q53 (@Transfer.Prog.models_empty q52) q54 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q53 q57 q54 :); have q76 := (fun (q55 : ShelfModel.Sample → StationField) (q56 : Rep q52 q5 q55) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5 _ q55 q58 q56 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q59 :); have q75 := (fun (q61 : Reidx q52) (q62 : (i : ShelfModel.Sample) → Matrix (q53 (q61.run i)) (q53
        (q61.run i)) (q55 (q61.run i)).K) (q63 : Rep q61.stage A q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q55 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q56 q61) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q53 (q61.run i)) q64 (Rep.reidx q54 q61) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ A _ q62 q65 q63 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q53 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q54 q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _
        (fun i => q53 (q61.run i)) q67 (Rep.reidx q54 q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q55 (q61.run i)) q68 (Rep.reidx q56 q61) :); have q70 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (NF.Gal q5) _ (fun i => Gal((q55 (q61.run i)).K/ℚ)) (@Transfer.Prog.models_empty q61.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q56 q61))) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (mat z) _
        (fun i => Matrix (q53 (q61.run i)) (q53 (q61.run i)) (q55 (q61.run i)).K) q71 q70 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (@Transfer.Prog.fits q61.stage
        ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) q19 A) (branch z) (fun i => ⟨⟨⟨PUnit.unit, q55 (q61.run i)⟩, q53 (q61.run i)⟩, q62 i⟩) q66 q73 :); (Transfer.doneBase q61.stage _ q74 :) :); (Transfer.discharge _ _ (mat z) _ _ q60 q75 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) StationField) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q78 :)
      have q90 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht A) q50
      have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q106 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ q6 q10 q7 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ q5 _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q12 :); have q105 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Matrix (q6 (q14.run i))
        (q6 (q14.run i)) (q2 (q14.run i)).K) (q16 : Rep q14.stage A q15) => have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ z.L _ (fun i => q6 (q14.run i)) q81 (Rep.reidx q7 q14) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (mat z) _ A _ q15 q82 q16 :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ q83 :); have q85 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)
        (branch z) q19 (vert z A) (fun i => ⟨⟨PUnit.unit, q2 (q14.run i)⟩, q6 (q14.run i)⟩) (fun i x => q15 i) q82 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q49 _ (fun (i : ShelfModel.Sample) =>
        ⨆ (i_1 : Gal((q2 (q14.run i)).K/ℚ)), rowHt (q15 i)) (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q85) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2
        (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q91 (Rep.reidx q7 q14) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => q6 (q14.run i)) q92 (Rep.reidx q7 q14) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)
        (NF.mat q5 q9 q9) _ A _ q15 q93 q16 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q5 q9 q9 A) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht A) _ (fun i => rowHt (q15 i))
        (@Transfer.Prog.models_empty q14.stage) q95 :); have q103 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q14.stage z.n q17) => have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q17
        (@Transfer.Prog.models_empty q14.stage) q18 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q50 _ (fun i =>
        Nat.cast (q17 i)) q86 q88 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q50 _ (fun i => Nat.cast (q17 i)) q96 q88 :); have q98 := (Transfer.tr_eq _ _ (htB z (vert z A)) (ht z A) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q89) (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q97) :); have q101 := (fun (q99 : ShelfModel.Sample) => q0 (q2 (q14.run q99)) (q6 (q14.run q99)) (q15 q99) (q17 q99) :);
        (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q103 :) :); (Transfer.discharge _ _ (mat z) _ _ q13 q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q108 :)
      exact Transfer.doneClose _ _ q110); clear A; intro capture capture A capture); rw [ciSup_const]

@[simp] theorem cheapB_vert (A : z.mat) : z.CheapB (z.vert A) ↔ z.Cheap A := by
  unfold CheapB Cheap
  rw [priceB_vert]

theorem Pass.cheap {z} {x y : ℝˢ} {A} (h : Pass z x y A) : z.Cheap A := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := price z A
   let q6 := x + ht z A
   let q7 := q6 - y
   let q8 := max q7 0
   let q9 := Tropic.Step.one q4
   let q10 := Tropic.Op.sub q4 q5 (ht z A)
   let q11 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => x) fun h => ht z A))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => q6) fun h => q7) (Tropic.fork q4 7 (fun h => y) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q10))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 x 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (ht z A) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q6 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q6)
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 y 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q6 19 rfl rfl) (Tropic.Op.subRow q4 q6 y)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (ht z A) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q5 19 rfl rfl) (Tropic.Op.subRow q4 q5 (ht z A))
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 8 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q11 6 q7 19 rfl rfl) q8 _ (@Tropic.spot_intro q4 q11 0 q8 19 rfl rfl)
     (@Tropic.Op.subRow q4 q8 q7))) _ q15
   have q17 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
   have q18 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q11 3 x 19 rfl rfl) (And.left (left h))
   let q20 := Tropic.Step.two q4
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.h) (Scale.v z.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
   let q22 := Scale.v z.sharp
   have q23 := Tropic.Step.cmp_link q4 q22 (Scale.v z.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q21)
   have q33 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 q5 (ht z A)) (price_le _ (ok h))
   have q34 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q11 9 q10 19 rfl rfl) q33
   have q35 := Tropic.spot_intro q4 q11 8 (Tropic.Op.sub q4 q8 q7) 19 rfl rfl
   have q36 := Tropic.Lin.ofGood _ _ true q5 false _ _ q35 (Tropic.Op.maxX q4 q7 (Tropic.Step.zero q4))
   have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q34
   have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q22 q9 q8) (@Iff.refl _) (covers h)
   have q52 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q54 := fun (q1 : ¬Cheap z A) => have q29 := (fun (q19 : Tropic.Cmp q4 q20 q5 y) => have q24 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q5 q9 q1) :); have q25 := (Tropic.Mag.weak q4 q11 (Scale.v (d z))
     (Scale.v (d z)) y (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q11 7 y 19 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q11 1 q9 19 rfl rfl) (And.right (right h)) q24 (Tropic.Mag.rootMark q4 (Scale.v
     (d z))) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 y 19 rfl rfl) q19 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q5 q9 q1) (Tropic.Mag.twoMark q4 (Scale.v
     (d z))) :); have q27 := (Tropic.Mag.plus q4 q11 (Scale.v (d z)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) q25 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) q26 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q5 19 rfl rfl) q1 q23 _ q27
     (@Tropic.checked q4 q11 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall q4 q11 true q5 true y (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q11 7 y 19 rfl rfl) q29 :);
     have q31 := (Tropic.Lin.plus q4 q11 true q5 (Tropic.Pack.spot (Nat.pow 19 3)) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q30 :); have q43 := (fun (q40 : Tropic.Good q4 true true q5) =>
     have q41 := (Tropic.Step.sign_zero q4 q5 (price_nonneg z A) q40 :); (Tropic.Step.cmp_z q4 (Scale.v (d z)) q5 q9 q1 q41 :) :); have q45 := (fun (q2 : ¬Tropic.Promo q4 true q5 q8) => have q32 := (Tropic.Lin.ofNotPromo q4 q11 q5 true q8
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q4 q11 0 q8 19 rfl rfl) q2 :); have q38 := (Tropic.Lin.plus q4 q11 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q32 (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q31) _ q38 :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot
     (Nat.pow 19 2)) (@Tropic.spot_intro q4 _ 2 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) q39 0 (@Tropic.checked q4 q11 _ 19 rfl rfl) q43 :) :);
     have q46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ q20 _ _ q46 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q5 q9 q1) :); have q49 := (Tropic.Mag.strong _ _ q22 _ _ _
     (Tropic.spot_intro q4 q11 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q5 19 rfl rfl) q1 q23 :); have q50 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q11 2 q5 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 0 q8 19 rfl rfl) q46 (Tropic.Step.cmp_z q4 (Scale.v (d z)) q5 q9 q1) (Tropic.Mag.twoMark q4 q22) :); have q51 := (Tropic.Mag.plus q4 q11 q22 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) q49 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) q50 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 19 rfl rfl) q48 q47 _ q51 q52 :); (Tropic.Mag.finish _ _ q53 :)
   exact Classical.byContradiction q54)

end Params
end OAI.NumberTheory.RankCircuits.Square
