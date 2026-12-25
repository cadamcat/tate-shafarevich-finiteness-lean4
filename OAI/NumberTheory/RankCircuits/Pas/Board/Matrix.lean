-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Height
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Compress
public import OAI.NumberTheory.RankCircuits.Pas.Axis
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

variable {S : Obj.{0}} {m : ℕˢ}

def zHt (P : zMat S) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (fun ρ => ℝ) (fun ρ => zHeight (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2)
  (delta% ρ.2) ℤ) (zMat S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) P) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    Matrix ρ.1.2 ρ.2 ℤ) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ℤ) (q9 : Rep q7.stage P q8) =>
                                    have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                    have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ P _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q11
                                    (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (zMat S) _ _ q6 q13 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
                                  exact Transfer.doneClose _ _ q16))
def zPas (m : ℕˢ) : zMat (HFin m) := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (delta% ρ.2)) (Fin (delta% ρ.2)) ℤ) (fun ρ => pasM (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m)
  (zMat (HFin m)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                            (HFin m) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin
                                            (q2 i)) q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin ρ.2) (Fin ρ.2) ℤ)
                                            (fun ρ => pasM ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) (zMat (HFin m)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                          exact Transfer.doneClose _ _ q12))
def zDiff (m : ℕˢ) : zMat (HFin m) := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (delta% ρ.2)) (Fin (delta% ρ.2)) ℤ) (fun ρ => diffM (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
  (fixed ℕ) Transfer.Prog.empty m) (zMat (HFin m)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                             (HFin m) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin
                                             (q2 i)) q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin ρ.2)
                                             (Fin ρ.2) ℤ) (fun ρ => diffM ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) (zMat (HFin m)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :);
                                             (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                           exact Transfer.doneClose _ _ q12))
def zShift (m : ℕˢ) (z : ℤˢ) : zMat (HFin m) := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Matrix (Fin (delta% (delta% ρ.1).2)) (Fin (delta% (delta% ρ.1).2)) ℤ) (fun ρ => shiftM (delta% (delta% ρ.1).2) (delta% ρ.2))
  (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) z) (zMat (HFin m)) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                                                       (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                       (HFin m) _ (fun i => Fin (q2 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q10 :); have q13 := (fun (q4 : ShelfModel.Sample → ℤ)
                                                       (q5 : Rep q1 z q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q4 q6 q5 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ =>
                                                       Matrix (Fin ρ.1.2) (Fin ρ.1.2) ℤ) (fun ρ => shiftM ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                       (fixed ℕ) Transfer.Prog.empty m) z) (zMat (HFin m)) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 Type ℤ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                                     exact Transfer.doneClose _ _ q17))

def hpShift (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) : zMat S :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) × ((delta% (delta% (delta% ρ.1).1).2) → ℤ)) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) (fun ρ => Port.vary (delta% (delta% ρ.1).2) fun s => shiftM (delta% (delta% (delta% ρ.1).1).2) ((delta% ρ.2) s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port
    (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℤ) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) (HP S
    (HFin m)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) z) (zMat S) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q31 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 i)) q6 q8 :);
         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q29 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (Fin (q4 (q11.run i)))) (q13 : Rep q11.stage x q12) =>
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q14 (@Transfer.tr_std q11.stage Type ℤ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q27 := (fun (q17 : Reidx q11.stage)
         (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → ℤ) (q19 : Rep q17.stage z q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i)))
         (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q5 q11) q17) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q12 (q17.run i)) q21 (Rep.reidx q13 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (Arr S
         (fixed ℤ)) _ z _ q18 q22 q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q3 q11) q17) :);
         have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q24 :); have q26 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ =>
         Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ))
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) z) (zMat S) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run i))⟩, q4 (q11.run (q17.run i))⟩, q12 (q17.run i)⟩, q18 i⟩) q23 q25 :); (Transfer.doneBase q17.stage _ q26 :) :);
         (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q16 q27 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q10 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
       exact Transfer.doneClose _ _ q35))

def hpNode (x : HP S (HFin m)) : S ⟶ᵢ fixed ℤ :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun ρ s => Nat.cast ((delta% ρ.2).get s).val) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port (delta% (delta% ρ.1).2) (Fin (delta% ρ.2))) (HP S (HFin m)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) (Arr S (fixed ℤ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 i)) q6 q8 :);
         have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q20 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (Fin (q4 (q11.run i)))) (q13 : Rep q11.stage x q12) =>
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ m _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ q12 q15 q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q14 (@Transfer.tr_std q11.stage Type ℤ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (@Transfer.Prog.fits q11.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ s => Nat.cast (ρ.2.get s).val) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m))
         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) (Arr S (fixed ℤ)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q4
         (q11.run i)⟩, q12 i⟩) q16 q18 :); (Transfer.doneBase q11.stage _ q19 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q10 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
       exact Transfer.doneClose _ _ q26))

def hpHalf (x : HP S (HFin (2*m))) : HP S (HFin m) :=
  hpSub x (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * (delta% ρ.2))) (Fin (delta% ρ.2))) (fun ρ => Port.half (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) (HP (HFin (2 * m))
    (HFin m)) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push q1 _ _ _ _ m _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                 (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _
                 (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (2 * m)) _ (fun i => Fin (Nat.cast 2 * q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
                 have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 i)) q9 q10 :);
                 have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * ρ.2)) (Fin ρ.2)) (fun ρ => Port.half ρ.2)
                 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) (HP (HFin (2 * m)) (HFin m)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q12 :); (Transfer.doneBase q1 _ q13 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
               exact Transfer.doneClose _ _ q16)))

def hpCoin (x : HP S (HFin (2*m))) : HP S (fixed Bool) :=
  hpSub x (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * (delta% ρ.2))) Bool) (fun ρ => Port.coin (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) (HP (HFin (2 * m)) (fixed Bool))
    (by
              (set_option backward.isDefEq.respectTransparency false in
               have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push q1 _ _ _ _ m _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                 (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _
                 (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (2 * m)) _ (fun i => Fin (Nat.cast 2 * q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 Port ρ.1.2 ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * ρ.2)) Bool) (fun ρ => Port.coin ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m)
                 (HP (HFin (2 * m)) (fixed Bool)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
               exact Transfer.doneClose _ _ q15)))

lemma zHt_nonneg (P : zMat S) : 0 ≤ zHt P := by
  (suffices q0 : ∀ {S : Type} (P : Matrix S S ℤ), 0 ≤ zHeight P from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q11 : ShelfModel.Stage) => have q24 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q12
        (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q15 :);
        have q23 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → Matrix (q12 (q17.run i)) (q12 (q17.run i)) ℤ) (q19 : Rep q17.stage P q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ P _ q18 q20 q19 :);
        have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q21 (@Transfer.tr_std q17.stage Type ℝ) :); (Transfer.doneBase q17.stage _ q22 :) :); (Transfer.discharge _ _ (zMat S) _ _ q16 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q24 :)
      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q5 :);
        have q33 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ℤ) (q9 : Rep q7.stage P q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ q8 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ S q2 q3 q7)) q9) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt P) _ (fun i => zHeight (q8 i)) q10 q27 :);
        have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q7.run q30)) (q8 q30) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q29 q31) :) :);
        (Transfer.discharge _ _ (zMat S) _ _ q6 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
      exact Transfer.doneClose _ _ q36); clear S zHt_nonneg P; intro S P)
  exact zHeight_nonneg P

lemma hpCoin_orth_half (x : HP S (HFin (2*m))) :
    hpOrth (hpCoin x) (hpHalf x) := by
  (suffices q0 : ∀ {S : Type} {m : ℕ} (x : Port S (Fin (Nat.cast (nat_lit 2) * m))), Port.Orth (Port.sub x (Port.coin m)) (Port.sub x (Port.half m)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q10 := 2 * m
      let q13 := HFin q10
      let q24 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m
      let q25 := HP q13 (fixed Bool)
      have q39 := fun (q26 : ShelfModel.Stage) => have q37 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 m q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push q26 _ _ _ _ m _ q27 (@Transfer.Prog.models_push q26 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26)
        (@Transfer.tr_std q26 ℕ _)) q28) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 2 * q27 i) (@Transfer.Prog.models_empty q26) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Fin (Nat.cast 2 * q27 i)) (@Transfer.Prog.models_empty q26) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed Bool) _ (fun i => Bool) q33 (@Transfer.tr_std q26 Type Bool) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q34 :); have q36 := (@Transfer.Prog.fits q26 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin
        (2 * ρ.2)) Bool) (fun ρ => Port.coin ρ.2) q24 q25 (fun i => ⟨PUnit.unit, q27 i⟩) q29 q35 :); (Transfer.doneBase q26 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q37 :)
      have q40 := Transfer.doneClose _ _ q39
      let q41 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * ρ.2)) Bool) (fun ρ => Port.coin ρ.2) q24 q25 q40
      let q51 := HP q13 (HFin m)
      have q66 := fun (q52 : ShelfModel.Stage) => have q64 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q52 m q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q53 (@Transfer.Prog.models_empty q52) q54 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push q52 _ _ _ _ m _ q53 (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q52)
        (@Transfer.tr_std q52 ℕ _)) q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 2 * q53 i) (@Transfer.Prog.models_empty q52) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Fin (Nat.cast 2 * q53 i)) (@Transfer.Prog.models_empty q52) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q55 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q53 i)) q59 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q61 :);
        have q63 := (@Transfer.Prog.fits q52 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * ρ.2)) (Fin ρ.2)) (fun ρ => Port.half ρ.2) q24 q51 (fun i => ⟨PUnit.unit, q53 i⟩) q55 q62 :); (Transfer.doneBase q52 _ q63 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type ℕ) q64 :)
      have q67 := Transfer.doneClose _ _ q66
      have q68 := @hpSub._proof_1 S q13 (HFin m) x (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Port (Fin (2 * ρ.2)) (Fin ρ.2)) (fun ρ => Port.half ρ.2) q24 q51 q67)
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q77 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push q1 _ _ _ _ m _ q5 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 2 * q5 i) (@Transfer.Prog.models_empty q1) q9 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Fin (Nat.cast 2 * q5 i)) q7 q12 :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q14 :); have q76 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Port (q2 (q16.run i)) (Fin (Nat.cast 2 * q5 (q16.run i)))) (q18 : Rep q16.stage x q17) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q6 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _
        (fun i => Bool) q21 (@Transfer.tr_std q16.stage Type Bool) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q16.run i))) q22 q20 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q6 q16)) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 2 * q5 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => Fin (Nat.cast 2 * q5 (q16.run i))) q21 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q45
        (@Transfer.tr_std q16.stage Type Bool) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q13) _ x _ q17 q46 q18 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q25 _ q41 _
        (fun i => Port.coin (q5 (q16.run i))) q47 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q19) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S q13 (fixed Bool) x q41) _ q48 :);
        have q50 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S (fixed Bool)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (fixed Bool)) (HFin m)) (hpCoin x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run i)⟩, Bool⟩, Fin (q5
        (q16.run i))⟩) (fun i => Port.sub (q17 i) (Port.coin (q5 (q16.run i)))) q23 q49 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ q68 _ (@Transfer.Prog.models_push _ _ _ q51 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q17
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q45 q20) q18) (@Transfer.Prog.rep_read _ _ _ _ q24 q51 q67 _ q19)) :); have q70 := (@Transfer.Prog.models_push q16.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S (HFin m)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S
        (fixed Bool)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S)
        (fixed Bool)) (HFin m)) (hpCoin x)) (hpHalf x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q16.run i)⟩, Bool⟩, Fin (q5 (q16.run i))⟩, Port.sub (q17 i) (Port.coin (q5 (q16.run i)))⟩) (fun i => Port.sub (q17 i) (Port.half (q5
        (q16.run i)))) q50 q69 :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q70 :); have q74 := (fun (q72 : ShelfModel.Sample) => @q0 (q2 (q16.run q72)) (q5 (q16.run q72)) (q17 q72) :);
        have q75 := (Transfer.finish (hpOrth (hpCoin x) (hpHalf x)) _ q71 q74 :); (Transfer.doneBase q16.stage _ q75 :) :); (Transfer.discharge _ _ (HP S q13) _ _ q15 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear S m hpCoin_orth_half x; intro S m x)
  exact (Port.coin_orth_half m).inside x

variable [HIdx S]

lemma zHt_zero : zHt (0 : zMat S) = 0 := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {x4 : Type}, (Finite x4) → @Eq ℝ (@zHeight x4 0) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q7 : ShelfModel.Stage) => have q20 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q11 :);
        have q19 := (fun (q13 : Reidx q7) (q14 : (i : ShelfModel.Sample) → Matrix (q8 (q13.run i)) (q8 (q13.run i)) ℤ) (q15 : @Rep q13.stage (zMat S) (fun i => Matrix (q8 (q13.run i)) (q8 (q13.run i)) ℤ) 0 q14) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 ℤ) (zMat S) _ 0 _ q14 q16 q15 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q17 (@Transfer.tr_std q13.stage Type ℝ) :); (Transfer.doneBase q13.stage _ q18 :) :);
        (Transfer.discharge _ _ (zMat S) _ _ q12 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q20 :)
      have q24 := @HMatrix.instZeroEl._proof_1 S S ℤ instMulZeroClassOfSemiring.toZero
      have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q31 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q23
        (Rep.reidx q3 q5)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ 0 _ (fun i => 0) q23 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q26 :);
        have q28 := (Transfer.tr_eq _ _ (@zHt S 0) _ _ _ q27 (@Transfer.tr_std q5.stage ℝ 0) :); have q30 := (Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => q0 (q6 q29)) :); (Transfer.doneBase q5.stage _ q30 :) :);
        (Transfer.dischargeProof _ _ _ h _ q4 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
      exact Transfer.doneClose _ _ q34); rename_i qc0; clear S qc0 zHt_zero h; intro S h)
  exact zHeight_zero

lemma zHt_one : zHt (1 : zMat S) = 0 := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {x4 : Type}, (Finite x4) → ∀ (capture : DecidableEq x4), @Eq ℝ (@zHeight x4 1) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q25 := fun (q10 : ShelfModel.Stage) => have q23 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 S q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q11
        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q14 :);
        have q22 := (fun (q16 : Reidx q10) (q17 : (i : ShelfModel.Sample) → Matrix (q11 (q16.run i)) (q11 (q16.run i)) ℤ) (q18 : @Rep q16.stage (zMat S) (fun i => Matrix (q11 (q16.run i)) (q11 (q16.run i)) ℤ) 1 q17) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q11 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 ℤ) (zMat S) _ 1 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q20 (@Transfer.tr_std q16.stage Type ℝ) :); (Transfer.doneBase q16.stage _ q21 :) :);
        (Transfer.discharge _ _ (zMat S) _ _ q15 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q23 :)
      have q27 := @HMatrix.instOneElOfZero._proof_1 S ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q37 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q35 := (fun (q7 : Reidx q5.stage)
        (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q7.run i)))) (q9 : Rep q7.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q7.run i)))) idxDec q8) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q8 q26 q9 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ 1 _ (fun i => 1) q26
        (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q29 :); have q31 := (Transfer.tr_eq _ _ (@zHt S 1) _ _ _ q30 (@Transfer.tr_std q7.stage ℝ 0) :);
        have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q6 (q7.run q32)) (q8 q32) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q31 q33) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q5))) q35 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
      exact Transfer.doneClose _ _ q40); rename_i qc0; clear S qc0 zHt_one h; intro S h capture)
  exact zHeight_one

lemma zHt_neg (P : zMat S) : zHt (-P) = zHt P := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {S : Type}, Finite S → ∀ (P : Matrix S S ℤ), zHeight (-P) = zHeight P from (by
      set_option backward.isDefEq.respectTransparency false in
      have q28 := fun (q13 : ShelfModel.Stage) => have q26 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q13 S q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q14
        (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q17 :);
        have q25 := (fun (q19 : Reidx q13) (q20 : (i : ShelfModel.Sample) → Matrix (q14 (q19.run i)) (q14 (q19.run i)) ℤ) (q21 : Rep q19.stage (-P) q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q14 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q15 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ (-P) _ q20 q22 q21 :);
        have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q23 (@Transfer.tr_std q19.stage Type ℝ) :); (Transfer.doneBase q19.stage _ q24 :) :); (Transfer.discharge _ _ (zMat S) _ _ q18 q25 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q26 :)
      have q30 := @HMatrix.instNegEl._proof_1 S S ℤ Int.instNegInt P
      have q49 := fun (q34 : ShelfModel.Stage) => have q47 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 S q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q35
        (@Transfer.Prog.models_empty q34) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q38 :);
        have q46 := (fun (q40 : Reidx q34) (q41 : (i : ShelfModel.Sample) → Matrix (q35 (q40.run i)) (q35 (q40.run i)) ℤ) (q42 : Rep q40.stage P q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q35 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q36 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ P _ q41 q43 q42 :);
        have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q44 (@Transfer.tr_std q40.stage Type ℝ) :); (Transfer.doneBase q40.stage _ q45 :) :); (Transfer.discharge _ _ (zMat S) _ _ q39 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q47 :)
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q56 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q5.run i)) q7 (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q8 :); have q55 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q10.run i))) (q2
        (q5.run (q10.run i))) ℤ) (q12 : Rep q10.stage P q11) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q5) q10) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ q30 _ (@Transfer.Prog.models_push _ _ _ _ _ P _ q11 (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q29 (Rep.reidx (Rep.reidx q3 q5) q10)) q12) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ (-P) _ (fun i => -q11 i) q29 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q32 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ q11 q29 q12) :); have q51 := (Transfer.tr_eq _ _ (zHt (-P)) (zHt P) _ _ q33 q50 :); have q53 := (fun
        (q52 : ShelfModel.Sample) => q0 (q6 (q10.run q52)) (q11 q52) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q51 q53) :) :); (Transfer.discharge _ _ (zMat S) _ _ q9 q55 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
      exact Transfer.doneClose _ _ q59); rename_i qc0; clear S qc0 zHt_neg P h; intro S h P)
  exact zHeight_neg P

lemma zHt_add (P Q : zMat S) : zHt (P+Q) ≤ max (zHt P) (zHt Q) + 1 := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {S : Type}, Finite S → ∀ (P Q : Matrix S S ℤ), zHeight (P + Q) ≤ max (zHeight P) (zHeight Q) + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q28 := fixed ℝ
      have q35 := fun (q19 : ShelfModel.Stage) => have q33 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 S q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q20
        (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q23 :);
        have q32 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → Matrix (q20 (q25.run i)) (q20 (q25.run i)) ℤ) (q27 : Rep q25.stage (P + Q) q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ (P + Q) _ q26 q29 q27 :);
        have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ q28 _ q30 (@Transfer.tr_std q25.stage Type ℝ) :); (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ (zMat S) _ _ q24 q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q33 :)
      have q37 := @HMatrix.instAddEl._proof_1 S S ℤ Int.instAdd P Q
      have q42 := @instAddHy._proof_1 ℝ Real.instAdd (max (zHt P) (zHt Q)) 1
      have q43 := @instMaxHy._proof_1 ℝ Real.instMax (zHt P) (zHt Q)
      have q59 := fun (q44 : ShelfModel.Stage) => have q57 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q44 S q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q45
        (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q45 q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q48 :);
        have q56 := (fun (q50 : Reidx q44) (q51 : (i : ShelfModel.Sample) → Matrix (q45 (q50.run i)) (q45 (q50.run i)) ℤ) (q52 : Rep q50.stage P q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q45 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q46 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ P _ q51 q53 q52 :);
        have q55 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ q28 _ q54 (@Transfer.tr_std q50.stage Type ℝ) :); (Transfer.doneBase q50.stage _ q55 :) :); (Transfer.discharge _ _ (zMat S) _ _ q49 q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q57 :)
      have q77 := fun (q62 : ShelfModel.Stage) => have q75 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q62 S q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q63
        (@Transfer.Prog.models_empty q62) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q63 q65 q64 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q66 :);
        have q74 := (fun (q68 : Reidx q62) (q69 : (i : ShelfModel.Sample) → Matrix (q63 (q68.run i)) (q63 (q68.run i)) ℤ) (q70 : Rep q68.stage Q q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q63 (q68.run i)) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q64 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ Q _ q69 q71 q70 :);
        have q73 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ q28 _ q72 (@Transfer.tr_std q68.stage Type ℝ) :); (Transfer.doneBase q68.stage _ q73 :) :); (Transfer.discharge _ _ (zMat S) _ _ q67 q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q75 :)
      have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q90 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q5.run i)) q7 (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q8 :); have q89 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q10.run i))) (q2
        (q5.run (q10.run i))) ℤ) (q12 : Rep q10.stage P q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q5) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q5) q10) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q14 :); have q88 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q10.run (q16.run i)))) (q2 (q5.run (q10.run
        (q16.run i)))) ℤ) (q18 : Rep q16.stage Q q17) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ q37 _ (@Transfer.Prog.models_push _ _ _ _ _ Q _ q17 (@Transfer.Prog.models_push _ _ _ _ _ P _ _
        (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q36 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q16)) (@Rep.reidx _ _ _ P q11 q12 q16)) q18) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ (P + Q) _
        (fun i => q11 (q16.run i) + q17 i) q36 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (zHt (P + Q)) _ (fun i => zHeight (q11
        (q16.run i) + q17 i)) (@Transfer.Prog.models_empty q16.stage) q40 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q36 (@Rep.reidx _ _ _ P q11 q12 q16)) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (zHt P) _ (fun i => zHeight (q11 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q60 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _
        (@Transfer.Prog.models_push _ _ _ _ _ Q _ q17 q36 q18) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (zHt Q) _ (fun i => zHeight (q17 i)) q61 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (max
        (zHt P) (zHt Q)) _ (fun i => max (zHeight (q11 (q16.run i))) (zHeight (q17 i))) (@Transfer.Prog.models_empty q16.stage) (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q79) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ 1 _
        (fun i => 1) q80 (@Transfer.tr_std q16.stage ℝ 1) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (max (zHt P) (zHt Q) + 1) _ (fun i => max (zHeight (q11 (q16.run i))) (zHeight (q17 i)) + 1) q41
        (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q81) :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => q0 (q6 (q10.run (q16.run q84))) (q11 (q16.run q84))
        (q17 q84) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q83 q86) :) :); (Transfer.discharge _ _ (zMat S) _ _ q15 q88 :) :); (Transfer.discharge _ _ (zMat S) _ _ q9 q89 :) :);
        (Transfer.dischargeProof _ _ _ h _ q4 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
      exact Transfer.doneClose _ _ q93); rename_i qc0; clear S qc0 zHt_add P Q h; intro S h P Q)
  exact zHeight_add P Q

lemma zHt_mul (P Q : zMat S) : zHt (P*Q) ≤ zHt P + zHt Q := by
  (suffices q0 : ∀ {x5 : Type}, ∀ (capture : Fintype x5), ∀ (x7 : Matrix x5 x5 ℤ), ∀ (x8 : Matrix x5 x5 ℤ), @LE.le ℝ _ (@zHeight x5 (@HMul.hMul (Matrix x5 x5 ℤ) (Matrix x5 x5 ℤ) (Matrix x5 x5 ℤ)
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x5 x5 x5 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x7 x8)) (zHeight x7 + zHeight x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q34 := fun (q19 : ShelfModel.Stage) => have q32 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 S q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q20
        (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q23 :);
        have q31 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → Matrix (q20 (q25.run i)) (q20 (q25.run i)) ℤ) (q27 : Rep q25.stage (P * Q) q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ (P * Q) _ q26 q28 q27 :);
        have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q29 (@Transfer.tr_std q25.stage Type ℝ) :); (Transfer.doneBase q25.stage _ q30 :) :); (Transfer.discharge _ _ (zMat S) _ _ q24 q31 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q32 :)
      have q36 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 P Q
      have q45 := @instAddHy._proof_1 ℝ Real.instAdd (zHt P) (zHt Q)
      have q61 := fun (q46 : ShelfModel.Stage) => have q59 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 S q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q47
        (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q47 q49 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q50 :);
        have q58 := (fun (q52 : Reidx q46) (q53 : (i : ShelfModel.Sample) → Matrix (q47 (q52.run i)) (q47 (q52.run i)) ℤ) (q54 : Rep q52.stage P q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q47 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q48 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ P _ q53 q55 q54 :);
        have q57 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q56 (@Transfer.tr_std q52.stage Type ℝ) :); (Transfer.doneBase q52.stage _ q57 :) :); (Transfer.discharge _ _ (zMat S) _ _ q51 q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q59 :)
      have q79 := fun (q64 : ShelfModel.Stage) => have q77 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q64 S q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q65
        (@Transfer.Prog.models_empty q64) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q65 q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q68 :);
        have q76 := (fun (q70 : Reidx q64) (q71 : (i : ShelfModel.Sample) → Matrix (q65 (q70.run i)) (q65 (q70.run i)) ℤ) (q72 : Rep q70.stage Q q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q65 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q66 q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _ Q _ q71 q73 q72 :);
        have q75 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ (fixed ℝ) _ q74 (@Transfer.tr_std q70.stage Type ℝ) :); (Transfer.doneBase q70.stage _ q75 :) :); (Transfer.discharge _ _ (zMat S) _ _ q69 q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 1) Type) q77 :)
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q90 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q8 :); have q89 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ℤ)
        (q12 : Rep q10.stage P q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℤ) _ _ q14 :); have q88 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run (q16.run i)))) (q2 (q4.run (q10.run (q16.run i)))) ℤ) (q18 : Rep q16.stage Q q17) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q16.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run (q16.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ (fun i => q5 (q10.run (q16.run i))) q38 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) _ P _ (fun i => q11
        (q16.run i)) q39 (Rep.reidx q12 q16) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) _ Q _ q17 q40 q18 :); have q42 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (P * Q) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩) (fun i => q11
        (q16.run i) * q17 i) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q41) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt
        (P * Q)) _ (fun i => zHeight (q11 (q16.run i) * q17 i)) (@Transfer.Prog.models_empty q16.stage) q43 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q35
        (Rep.reidx q12 q16)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt P) _ (fun i => zHeight (q11 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q62 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q79) _ (@Transfer.Prog.models_push _ _ _ _ _ Q _ q17 q35 q18) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt Q) _ (fun i => zHeight (q17 i)) q63 q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (zHt P + zHt Q) _ (fun i => zHeight (q11 (q16.run i)) + zHeight (q17 i)) q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q81) :); have q83 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q16.run q84)))) (q5 (q10.run (q16.run q84))) (q11 (q16.run q84)) (q17 q84) :); (Transfer.doneBase q16.stage _
        (Transfer.finish _ _ q83 q86) :) :); (Transfer.discharge _ _ (zMat S) _ _ q15 q88 :) :); (Transfer.discharge _ _ (zMat S) _ _ q9 q89 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :)
      exact Transfer.doneClose _ _ q94); rename_i qc0; clear S qc0 zHt_mul P Q; intro S capture P Q)
  exact zHeight_mul P Q

lemma zHt_hpShift (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) {u : ℝˢ}
    (hu : 0 ≤ u) (hz : ∀ s, |(z s : ℝˢ)| ≤ m * hexp u) :
    zHt (hpShift x z) ≤ m * (6+u) := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {x10 : Type}, (Finite x10) → ∀ {x12 : ℝ}, (0 ≤ x12) → ∀ (x14 : x10 → ℤ), ∀ {x15 : ℕ}, (∀ (s : x10), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast (R := ℝ) (x14 s))) (Nat.cast
     (R := ℝ) x15 * Real.exp x12)) → ∀ (x : Port x10 (Fin x15)), zHeight (Port.vary x fun (s : x10) => shiftM x15 (x14 s)) ≤ Nat.cast (R := ℝ) x15 * (Nat.cast (R := ℝ) (nat_lit 6) + x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed ℝ
      let q21 := Arr S (fixed ℤ)
      have q49 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (α := ℝ) m) (hexp u)
      have q86 := fun (q71 : ShelfModel.Stage) => have q84 := (fun (q72 : ShelfModel.Sample → Type) (q73 : Rep q71 S q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q72
        (@Transfer.Prog.models_empty q71) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q72 q74 q73 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q75 :);
        have q83 := (fun (q77 : Reidx q71) (q78 : (i : ShelfModel.Sample) → Matrix (q72 (q77.run i)) (q72 (q77.run i)) ℤ) (q79 : Rep q77.stage (hpShift x z) q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q72 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q73 q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) _
        (hpShift x z) _ q78 q80 q79 :); have q82 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => zHeight ρ.2) _ q9 _ q81 (@Transfer.tr_std q77.stage Type ℝ) :); (Transfer.doneBase q77.stage _ q82 :) :); (Transfer.discharge _ _
        (zMat S) _ _ q76 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 1) Type) q84 :)
      have q120 := fun (q87 : ShelfModel.Stage) => have q118 := (fun (q88 : ShelfModel.Sample → Type) (q89 : Rep q87 S q88) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q88
        (@Transfer.Prog.models_empty q87) q89 :); have q116 := (fun (q90 : ShelfModel.Sample → ℕ) (q91 : Rep q87 m q90) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q90 (@Transfer.Prog.models_empty q87) q91 :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q90 i)) q92 q94 :);
        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q95 :); have q114 := (fun (q97 : Reidx q87) (q98 : (i : ShelfModel.Sample) → Port (q88 (q97.run i)) (Fin (q90 (q97.run i)))) (q99 : Rep q97.stage x q98) =>
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q88 (q97.run i)) (@Transfer.Prog.models_empty q97.stage) (Rep.reidx q89 q97) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q100 (@Transfer.tr_std q97.stage Type ℤ) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q113 := (fun (q103 : Reidx q97.stage)
        (q104 : (i : ShelfModel.Sample) → q88 (q97.run (q103.run i)) → ℤ) (q105 : Rep q103.stage z q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q88 (q97.run (q103.run i)))
        (@Transfer.Prog.models_empty q103.stage) (Rep.reidx (Rep.reidx q89 q97) q103) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q90 (q97.run (q103.run i))) q106 (Rep.reidx
        (Rep.reidx q91 q97) q103) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q98 (q103.run i)) q107 (Rep.reidx q99 q103) :); have q109 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2 → ℤ) q21 _ z _ q104 q108 q105 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q88 (q97.run (q103.run i))) q106 (Rep.reidx (Rep.reidx q89 q97) q103) :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q110 :); have q112 := (@Transfer.Prog.fits q103.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) q21 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) z) (zMat S) (fun i => ⟨⟨⟨⟨PUnit.unit, q88 (q97.run (q103.run i))⟩, q90 (q97.run (q103.run i))⟩, q98 (q103.run i)⟩, q104 i⟩) q109 q111 :);
        (Transfer.doneBase q103.stage _ q112 :) :); (Transfer.discharge _ _ q21 _ _ q102 q113 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q96 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 Type ℕ) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q118 :)
      have q129 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
      have q130 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (α := ℝ) m) (6 + u)
      have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q149 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _
        (fun i => 0) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ 0) :); have q147 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q5.stage u q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q9 _ u _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q146 := (fun (q13 : Reidx q5.stage) (q14 : ∀ (i : ShelfModel.Sample), 0 ≤ q7 (q13.run i)) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q15 (@Transfer.tr_std q13.stage Type ℤ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
        have q145 := (fun (q18 : Reidx q13.stage) (q19 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q18.run i))) → ℤ) (q20 : Rep q18.stage z q19) => have q143 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q18.stage m q22) =>
        have q58 : (∀ (q24 : Obj.El S), ∀ (q25 : Reidx q18.stage), ∀ (q26 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q18.run (q25.run i))))), (Rep q25.stage q24 q26) → @Transfer.Tr q25.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q9 (Transfer.Prog.push Unit (fun ρ => ℝ) q9 Transfer.Prog.empty |hintCast (α := ℝ) (ieval z q24)|) (hnatCast
          (α := ℝ) m * hexp u))) (fun (i : ShelfModel.Sample) => @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Int.cast (R := ℝ) (q19 (q25.run i) (q26 i))|⟩, Nat.cast (R := ℝ) (q22
          (q25.run i)) * Real.exp (q7 (q13.run (q18.run (q25.run i))))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Int.cast (R := ℝ) (q19 (q25.run i) (q26 i))|⟩, Nat.cast (R := ℝ) (q22 (q25.run i)) * Real.exp (q7 (q13.run (q18.run
          (q25.run i))))⟩)))) := (fun (q24 : Obj.El S) (q25 : Reidx q18.stage) (q26 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q18.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => let q28 := (hintCast (α := ℝ) (ieval z q24) :);
        have q29 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q28 :); have q37 := (fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q30 q28 q31) => have q33 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ q28 _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q9 _ q33 (@Transfer.tr_std q30 Type ℝ) :); (Transfer.doneBase q30 _ q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℝ) q35 :) :); have q38 := (@hintCast._proof_1 ℝ Real.instIntCast (ieval z q24) :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q18) q25 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q13.run (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q39 :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q40 (@Transfer.tr_std q25.stage Type ℤ) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ z _ (fun i => q19 (q25.run i)) q41
        (Rep.reidx q20 q25) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q24 _ q26 q42 q27 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed ℤ) z q24) _ q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval z q24) _ (fun i => q19 (q25.run i) (q26 i)) (@Transfer.Prog.models_empty q25.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q28 _
        (fun i => Int.cast (R := ℝ) (q19 (q25.run i) (q26 i))) (@Transfer.Prog.models_empty q25.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q45) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (|q28|) _ (fun i => |Int.cast (R := ℝ) (q19 (q25.run i) (q26 i))|) (@Transfer.Prog.models_empty q25.stage) (Transfer.rep_rewrite _ _ _ q29 _ _ q47) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q22 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q23 q25) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (α := ℝ) m) _ (fun i => Nat.cast (R := ℝ) (q22 (q25.run i))) (@Transfer.Prog.models_empty q25.stage) q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ u _ (fun i => q7 (q13.run (q18.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q18) q25) :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 u) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hexp u) _ (fun i => Real.exp (q7 (q13.run (q18.run (q25.run i))))) q52 q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (α := ℝ) m * hexp u) _ (fun i => Nat.cast (R := ℝ) (q22 (q25.run i)) * Real.exp (q7 (q13.run (q18.run (q25.run i))))) q48
        (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q55) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :) :); have q59 := (@Transfer.tr_all q18.stage S (fun i => q2 (q5.run (q13.run (q18.run i)))) (fun s => |hintCast (α := ℝ)
        (ieval z s)| ≤ hnatCast (α := ℝ) m * hexp u) (fun i s => |Int.cast (R := ℝ) (q19 i s)| ≤ Nat.cast (R := ℝ) (q22 i) * Real.exp (q7 (q13.run (q18.run i)))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q18) q58 :); have q142 := (fun
        (q60 : Reidx q18.stage) (q61 : ∀ (i : ShelfModel.Sample) (s : q2 (q5.run (q13.run (q18.run (q60.run i))))), |Int.cast (R := ℝ) (q19 (q60.run i) s)| ≤ Nat.cast (R := ℝ) (q22 (q60.run i)) * Real.exp (q7 (q13.run (q18.run
        (q60.run i))))) => have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q22 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q23 q60) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q62 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q18) q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q13.run (q18.run
        (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q22 (q60.run i))) q65 q63 :);
        have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q66 :); have q140 := (fun (q68 : Reidx q60.stage) (q69 : (i : ShelfModel.Sample) → Port (q2 (q5.run (q13.run (q18.run (q60.run (q68.run i)))))) (Fin (q22
        (q60.run (q68.run i))))) (q70 : Rep q68.stage x q69) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q13.run (q18.run (q60.run (q68.run i))))))
        (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ S _ q64 q68) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q22 (q60.run (q68.run i))) q121 (Rep.reidx (Rep.reidx q23 q60) q68) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ q69 q122 q70 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) q21 _ z _ (fun i => q19 (q60.run (q68.run i))) q123
        (@Rep.reidx _ q21 _ z _ (@Rep.reidx _ q21 _ z q19 q20 q60) q68) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ q124 :); have q126 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (hpShift x z) (fun i => ⟨PUnit.unit, q2 (q5.run (q13.run (q18.run (q60.run (q68.run i)))))⟩)
        (fun i => Port.vary (q69 i) fun s => shiftM (q22 (q60.run (q68.run i))) (q19 (q60.run (q68.run i)) s)) q121 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q126 :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (zHt (hpShift x z)) _ (fun i => zHeight (Port.vary (q69 i) fun s => shiftM (q22 (q60.run (q68.run i))) (q19 (q60.run (q68.run i)) s)))
        (@Transfer.Prog.models_empty q68.stage) q127 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (α := ℝ) m) _ (fun i => Nat.cast (R := ℝ) (q22 (q60.run (q68.run i)))) (@Transfer.Prog.models_empty q68.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (@hnatCast._proof_1 ℝ Real.instNatCast m) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q68.stage) (Rep.reidx (Rep.reidx q23 q60) q68))) :);
        have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 6 u) _ (@Transfer.Prog.models_push _ _ _ q9 _ u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q68.stage)
        (@Transfer.tr_std _ ℝ _)) (@Rep.reidx _ q9 _ u _ (@Rep.reidx _ q9 _ u _ (Rep.reidx (Rep.reidx q8 q13) q18) q60) q68)) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (6 + u) _ (fun i => Nat.cast (R := ℝ) 6 + q7
        (q13.run (q18.run (q60.run (q68.run i))))) q131 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (α := ℝ) m * (6 + u)) _ (fun i => Nat.cast (R := ℝ) (q22 (q60.run (q68.run i))) * (Nat.cast
        (R := ℝ) 6 + q7 (q13.run (q18.run (q60.run (q68.run i)))))) q128 (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q133) :); have q135 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q134 :); have q138 := (fun
        (q136 : ShelfModel.Sample) => q0 (q6 (q13.run (q18.run (q60.run (q68.run q136))))) (q14 (q18.run (q60.run (q68.run q136)))) _ (q61 (q68.run q136)) (q69 q136) :); (Transfer.doneBase q68.stage _ (Transfer.finish _ _ q135 q138) :) :);
        (Transfer.discharge _ _ (HP S (HFin m)) _ _ q67 q140 :) :); (Transfer.dischargeProof _ _ _ hz _ q59 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q143 :) :);
        (Transfer.discharge _ _ q21 _ _ q17 q145 :) :); (Transfer.dischargeProof _ _ _ hu _ q12 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℝ) q147 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q150 :)
      exact Transfer.doneClose _ _ q152); rename_i qc0; clear S m qc0 zHt_hpShift x z u hu hz h; intro S h u hu z m hz x)
  let := Fintype.ofFinite S
  exact zHeight_vary _ _ (by positivity) (fun s => zHeight_shiftM hu (hz s))

lemma hpShift_add (x : HP S (HFin m)) (z w : S ⟶ᵢ fixed ℤ)
    (hw : hpFree x w) :
    hpShift x (z+w) = hpShift x z * hpShift x w := by
  (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : ℕ}, ∀ (x10 : Port x8 (Fin x9)), ∀ (x11 : x8 → ℤ), (Port.Free x10 x11) → ∀ (x13 : x8 → ℤ), ∀ (capture : Fintype x8), @Eq (Matrix x8 x8 ℤ) (Port.vary x10 fun s => shiftM x9 ((x13 + x11) s)) (@HMul.hMul
     (Matrix x8 x8 ℤ) (Matrix x8 x8 ℤ) (Matrix x8 x8 ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Port.vary x10 fun s => shiftM x9 (x13 s)) (Port.vary x10
     fun s => shiftM x9 (x11 s))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q15 := HP S (HFin m)
      let q22 := Arr S (fixed ℤ)
      have q74 := fun (q42 : ShelfModel.Stage) => have q72 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 S q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q43 (@Transfer.Prog.models_empty q42) q44 :);
        have q70 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q42 m q45) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q45 (@Transfer.Prog.models_empty q42) q46 :); have q49 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q45 i)) q47 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q50 :);
        have q69 := (fun (q52 : Reidx q42) (q53 : (i : ShelfModel.Sample) → Port (q43 (q52.run i)) (Fin (q45 (q52.run i)))) (q54 : Rep q52.stage x q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q43
        (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q44 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q55 (@Transfer.tr_std q52.stage Type ℤ) :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q68 := (fun (q58 : Reidx q52.stage) (q59 : (i : ShelfModel.Sample) → q43 (q52.run (q58.run i)) → ℤ) (q60 : Rep q58.stage (z + w) q59) =>
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q43 (q52.run (q58.run i))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q44 q52) q58) :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q45 (q52.run (q58.run i))) q61 (Rep.reidx (Rep.reidx q46 q52) q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 _ x _ (fun i => q53 (q58.run i)) q62
        (Rep.reidx q54 q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) q22 _ (z + w) _ q59 q63 q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q43 (q52.run (q58.run i))) q61
        (Rep.reidx (Rep.reidx q44 q52) q58) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q65 :); have q67 := (@Transfer.Prog.fits q58.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2
        (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ =>
        ρ.1.1.2 → ℤ) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) m) x) (z + w)) (zMat S) (fun i => ⟨⟨⟨⟨PUnit.unit, q43 (q52.run (q58.run i))⟩, q45 (q52.run (q58.run i))⟩, q53 (q58.run i)⟩, q59 i⟩) q64 q66 :); (Transfer.doneBase q58.stage _ q67 :) :);
        (Transfer.discharge _ _ q22 _ _ q57 q68 :) :); (Transfer.discharge _ _ q15 _ _ q51 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q72 :)
      have q86 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (hpShift x z) (hpShift x w)
      have q123 := fun (q91 : ShelfModel.Stage) => have q121 := (fun (q92 : ShelfModel.Sample → Type) (q93 : Rep q91 S q92) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q92 (@Transfer.Prog.models_empty q91) q93 :);
        have q119 := (fun (q94 : ShelfModel.Sample → ℕ) (q95 : Rep q91 m q94) => have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q94 (@Transfer.Prog.models_empty q91) q95 :); have q98 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q94 i)) q96 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q99 :);
        have q118 := (fun (q101 : Reidx q91) (q102 : (i : ShelfModel.Sample) → Port (q92 (q101.run i)) (Fin (q94 (q101.run i)))) (q103 : Rep q101.stage x q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
        q92 (q101.run i)) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q93 q101) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q104 (@Transfer.tr_std q101.stage Type ℤ) :);
        have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q117 := (fun (q107 : Reidx q101.stage) (q108 : (i : ShelfModel.Sample) → q92 (q101.run (q107.run i)) → ℤ) (q109 : Rep q107.stage z q108) =>
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q92 (q101.run (q107.run i))) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q93 q101) q107) :); have q111 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q94 (q101.run (q107.run i))) q110 (Rep.reidx (Rep.reidx q95 q101) q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 _ x _ (fun i => q102 (q107.run i)) q111
        (Rep.reidx q103 q107) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) q22 _ z _ q108 q112 q109 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q92 (q101.run (q107.run i))) q110
        (Rep.reidx (Rep.reidx q93 q101) q107) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q114 :); have q116 := (@Transfer.Prog.fits q107.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2
        (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ =>
        ρ.1.1.2 → ℤ) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) m) x) z) (zMat S) (fun i => ⟨⟨⟨⟨PUnit.unit, q92 (q101.run (q107.run i))⟩, q94 (q101.run (q107.run i))⟩, q102 (q107.run i)⟩, q108 i⟩) q113 q115 :); (Transfer.doneBase q107.stage _ q116 :) :);
        (Transfer.discharge _ _ q22 _ _ q106 q117 :) :); (Transfer.discharge _ _ q15 _ _ q100 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 Type ℕ) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type 1) Type) q121 :)
      have q158 := fun (q126 : ShelfModel.Stage) => have q156 := (fun (q127 : ShelfModel.Sample → Type) (q128 : Rep q126 S q127) => have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q127
        (@Transfer.Prog.models_empty q126) q128 :); have q154 := (fun (q129 : ShelfModel.Sample → ℕ) (q130 : Rep q126 m q129) => have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q129
        (@Transfer.Prog.models_empty q126) q130 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q129 i)) q131 q133 :);
        have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q134 :); have q153 := (fun (q136 : Reidx q126) (q137 : (i : ShelfModel.Sample) → Port (q127 (q136.run i)) (Fin (q129 (q136.run i))))
        (q138 : Rep q136.stage x q137) => have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q127 (q136.run i)) (@Transfer.Prog.models_empty q136.stage) (Rep.reidx q128 q136) :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q139 (@Transfer.tr_std q136.stage Type ℤ) :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q140 :); have q152 := (fun
        (q142 : Reidx q136.stage) (q143 : (i : ShelfModel.Sample) → q127 (q136.run (q142.run i)) → ℤ) (q144 : Rep q142.stage w q143) => have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q127 (q136.run
        (q142.run i))) (@Transfer.Prog.models_empty q142.stage) (Rep.reidx (Rep.reidx q128 q136) q142) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q129 (q136.run (q142.run i))) q145 (Rep.reidx
        (Rep.reidx q130 q136) q142) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 _ x _ (fun i => q137 (q142.run i)) q146 (Rep.reidx q138 q142) :); have q148 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ℤ) q22 _ w _ q143 q147 q144 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q127 (q136.run (q142.run i))) q145 (Rep.reidx (Rep.reidx q128 q136) q142) :);
        have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q149 :); have q151 := (@Transfer.Prog.fits q142.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) q22 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) m) x) w) (zMat S)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q127 (q136.run (q142.run i))⟩, q129 (q136.run (q142.run i))⟩, q137 (q142.run i)⟩, q143 i⟩) q148 q150 :); (Transfer.doneBase q142.stage _ q151 :) :); (Transfer.discharge _ _ q22 _ _ q141 q152 :) :);
        (Transfer.discharge _ _ q15 _ _ q135 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q126 Type ℕ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q126 (Type 1) Type) q156 :)
      have q176 := fun (q1 : ShelfModel.Stage) => have q174 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q172 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :); have q171 := (fun
        (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (Fin (q5 (q12.run i)))) (q14 : Rep q12.stage x q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q16 (@Transfer.tr_std q12.stage Type ℤ) :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q170 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run i)) → ℤ) (q21 : Rep q19.stage w q20) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ m _ (fun i => q5 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q6 q12) q19) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin m) _ (fun i => Fin (q5 (q12.run (q19.run i)))) q23 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q26
        (@Transfer.tr_std q19.stage Type ℤ) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q15 _ x _ (fun i => q13 (q19.run i)) q27 (@Rep.reidx _ q15 _ x q13 q14 q19) :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2 → ρ.1.2) q22 _ w _ q20 q28 q21 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Free ρ.1.2 ρ.2) _ _ q29 :); have q169 := (fun (q31 : Reidx q19.stage) (q32 : ∀ (i : ShelfModel.Sample), Port.Free (q13
        (q19.run (q31.run i))) (q20 (q31.run i))) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q19.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q19) q31) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q33 (@Transfer.tr_std q31.stage Type ℤ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q34 :); have q168 := (fun (q36 : Reidx q31.stage) (q37 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run (q31.run (q36.run i)))) → ℤ) (q38 : Rep q36.stage z q37) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q12) q19) q31) q36 :); have q88 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q31) q36 :); have q166 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → Fintype (q2 (q12.run (q19.run (q31.run
        (q36.run (q39.run i))))))) (q41 : Rep q39.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q12.run (q19.run (q31.run (q36.run (q39.run i))))))) idxFin q40) => have q75 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q19) q31) q36) q39) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))) q75 (Rep.reidx q76 q39) :); have q78 := (Rep.reidx
        (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x q13 q14 q19) q31) q36) q39 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q15 _ x _ (fun i => q13 (q19.run (q31.run (q36.run
        (q39.run i))))) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) q22 _ z _ (fun i => q37 (q39.run i)) q75 (@Rep.reidx _ q22 _ z q37 q38 q39) :); have q81 := (Rep.reidx (@Rep.reidx _ q22 _ w _
        (@Rep.reidx _ q22 _ w q20 q21 q31) q36) q39 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℤ) q22 _ w _ (fun i => q20 (q31.run (q36.run (q39.run i)))) q80 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddElArrFixed._proof_1 S ℤ Int.instAdd z w) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) q22 _ (z + w) _ (fun i => q37 (q39.run i) + q20 (q31.run (q36.run (q39.run i)))) q79 q83 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))) q75
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q31) q36) q39) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q19.run (q31.run (q36.run
        (q39.run i)))))) q87 (Rep.reidx q88 q39) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q40 q89 q41 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q123) _
        (@Transfer.Prog.models_push _ _ _ q22 _ z _ _ q79 (@Rep.reidx _ q22 _ z q37 q38 q39)) :); have q125 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (hpShift x z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q31.run (q36.run
        (q39.run i)))))⟩, q2 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))⟩, q2 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))⟩, q40 i⟩) (fun i => Port.vary (q13 (q19.run (q31.run (q36.run (q39.run i))))) fun s => shiftM (q5
        (q12.run (q19.run (q31.run (q36.run (q39.run i)))))) (q37 (q39.run i) s)) q90 q124 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q158) _ (@Transfer.Prog.models_push _ _ _ q22 _ w _ _ q79 q81) :);
        have q160 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) (hpShift x z)) (hpShift x w) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))⟩, q2 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))⟩, q2 (q12.run
        (q19.run (q31.run (q36.run (q39.run i)))))⟩, q40 i⟩, Port.vary (q13 (q19.run (q31.run (q36.run (q39.run i))))) fun s => shiftM (q5 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))) (q37 (q39.run i) s)⟩) (fun i => Port.vary (q13
        (q19.run (q31.run (q36.run (q39.run i))))) fun s => shiftM (q5 (q12.run (q19.run (q31.run (q36.run (q39.run i)))))) (q20 (q31.run (q36.run (q39.run i))) s)) q125 q159 :); have q161 := (Transfer.tr_eq _ _ (hpShift x (z + w))
        (hpShift x z * hpShift x w) _ _ q85 (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q160) :); have q164 := (fun (q162 : ShelfModel.Sample) => q0 _ _ (q32 (q36.run (q39.run q162))) (q37 (q39.run q162)) (q40 q162) :);
        (Transfer.doneBase q39.stage _ (Transfer.finish _ _ q161 q164) :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q31) q36))) q166 :) :); (Transfer.discharge _ _ q22 _ _ q35 q168 :) :); (Transfer.dischargeProof _ _ _ hw _ q30 q169 :) :);
        (Transfer.discharge _ _ q22 _ _ q18 q170 :) :); (Transfer.discharge _ _ q15 _ _ q11 q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q172 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q174 :)
      exact Transfer.doneClose _ _ q176); rename_i qc0; clear S m qc0 hpShift_add x z w hw; intro S m x w hw z capture)
  simp only [Pi.add_apply,shiftM_add]
  exact x.vary_mul _ _ (hw.map _)

lemma hpShift_zero (x : HP S (HFin m)) : hpShift x 0 = 1 := by
  (suffices q0 : ∀ {x5 : Type}, ∀ {x6 : ℕ}, ∀ (x7 : Port x5 (Fin x6)), ∀ (capture : DecidableEq x5), @Eq (Matrix x5 x5 ℤ) (@Port.vary x5 (Fin x6) ℤ x7 _ (fun (s : x5) => @shiftM x6 (@OfNat.ofNat (x5 → ℤ) (nat_lit 0) _ s))) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q51 := fun (q17 : ShelfModel.Stage) => have q49 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 S q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q47 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q17 m q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q20 (@Transfer.Prog.models_empty q17) q21 :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q20 i)) q22 q24 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q25 :); have q45 := (fun (q27 : Reidx q17) (q28 : (i : ShelfModel.Sample) → Port (q18 (q27.run i)) (Fin (q20 (q27.run i)))) (q29 : Rep q27.stage x q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q18 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q19 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q30 (@Transfer.tr_std q27.stage Type ℤ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q43 := (fun (q33 : Reidx q27.stage)
        (q34 : (i : ShelfModel.Sample) → q18 (q27.run (q33.run i)) → ℤ) (q35 : @Rep q33.stage (Arr S (fixed ℤ)) (fun i => q18 (q27.run (q33.run i)) → ℤ) 0 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q18 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q19 q27) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q20
        (q27.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q21 q27) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q28 (q33.run i)) q37 (Rep.reidx q29 q33) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) _ 0 _ q34 q38 q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q18 (q27.run
        (q33.run i))) q36 (Rep.reidx (Rep.reidx q19 q27) q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q40 :); have q42 := (@Transfer.Prog.fits q33.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) 0) (zMat S) (fun i => ⟨⟨⟨⟨PUnit.unit, q18 (q27.run (q33.run i))⟩, q20 (q27.run
        (q33.run i))⟩, q28 (q33.run i)⟩, q34 i⟩) q39 q41 :); (Transfer.doneBase q33.stage _ q42 :) :); (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q32 q43 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q26 q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q49 :)
      have q55 := @instZeroElArrFixed._proof_1 S ℤ instMulZeroClassOfSemiring.toZero
      have q58 := @HMatrix.instOneElOfZero._proof_1 S ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q69 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 i)) q6 q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q67 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (Fin (q4 (q11.run i)))) (q13 : Rep q11.stage x q12) =>
        have q65 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q2 (q11.run (q14.run i)))) (q16 : Rep q14.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q11.run
        (q14.run i)))) idxDec q15) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q11) q14) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q11.run (q14.run i))) q52 (Rep.reidx (Rep.reidx q5 q11) q14) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) _ x _ (fun i => q12 (q14.run i)) q53 (@Rep.reidx _ _ _ x q12 q13 q14) :); have q56 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2))
        (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) (HP S (HFin m)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) 0 (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q14.run i))⟩, q4 (q11.run (q14.run i))⟩, q12 (q14.run i)⟩) (fun i => 0) q54
        (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q52) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2)
        (DecEqObj S) _ idxDec _ q15 q52 q16 :); have q60 := (Transfer.tr_eq _ _ (hpShift x 0) _ _ _ q57 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q59) :); have q63 := (fun (q61 : ShelfModel.Sample) => @q0 (q2 (q11.run (q14.run q61))) (q4
        (q11.run (q14.run q61))) (q12 (q14.run q61)) (q15 q61) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q11))) q65 :) :); (Transfer.discharge _ _ (HP S (HFin m)) _ _ q10 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); rename_i qc0; clear S m qc0 hpShift_zero x; intro S m x capture)
  simp only [Pi.zero_apply,shiftM_zero]
  exact x.vary_one

omit [HIdx S] in
lemma hpShift_const (x : HP S (HFin m)) (z : ℤˢ) :
    hpShift x (iconst S z) = hpInf x (zShift m z) := by
  (suffices q0 : ∀ {S : Type} {m : ℕ} (x : Port S (Fin m)) (z : ℤ), (Port.vary x fun s => shiftM m ((fun x => z) s)) = Port.infM x (shiftM m z) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q14 := HP S (HFin m)
      have q50 := fun (q17 : ShelfModel.Stage) => have q48 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 S q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q46 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q17 m q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q20 (@Transfer.Prog.models_empty q17) q21 :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q20 i)) q22 q24 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q25 :); have q45 := (fun (q27 : Reidx q17) (q28 : (i : ShelfModel.Sample) → Port (q18 (q27.run i)) (Fin (q20 (q27.run i)))) (q29 : Rep q27.stage x q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q18 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q19 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q30 (@Transfer.tr_std q27.stage Type ℤ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q43 := (fun (q33 : Reidx q27.stage)
        (q34 : (i : ShelfModel.Sample) → q18 (q27.run (q33.run i)) → ℤ) (q35 : Rep q33.stage (iconst S z) q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q18 (q27.run (q33.run i)))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q19 q27) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q20 (q27.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q21 q27) q33) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q14 _ x _ (fun i => q28 (q33.run i)) q37 (Rep.reidx q29 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) _
        (iconst S z) _ q34 q38 q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q18 (q27.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q19 q27) q33) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q40 :); have q42 := (@Transfer.Prog.fits q33.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) × (ρ.1.1.2 → ℤ)) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.vary ρ.1.2 fun s => shiftM ρ.1.1.2 (ρ.2 s)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ))
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) (iconst S z)) (zMat S) (fun i => ⟨⟨⟨⟨PUnit.unit, q18 (q27.run (q33.run i))⟩, q20 (q27.run (q33.run i))⟩, q28 (q33.run i)⟩, q34 i⟩) q39 q41 :);
        (Transfer.doneBase q33.stage _ q42 :) :); (Transfer.discharge _ _ (Arr S (fixed ℤ)) _ _ q32 q43 :) :); (Transfer.discharge _ _ q14 _ _ q26 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q48 :)
      have q77 := fun (q61 : ShelfModel.Stage) => have q75 := (fun (q62 : ShelfModel.Sample → ℕ) (q63 : Rep q61 m q62) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q62 (@Transfer.Prog.models_empty q61) q63 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q62 i))
        (@Transfer.Prog.models_empty q61) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q62 i)) q69 q68 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℤ) _ _ q70 :); have q73 := (fun (q64 : ShelfModel.Sample → ℤ) (q65 : Rep q61 z q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q64 q66 q65 :); have q72 := (@Transfer.Prog.fits q61
        ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) ℤ) (fun ρ => shiftM ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty m) z) (zMat (HFin m)) (fun i => ⟨⟨PUnit.unit, q62 i⟩, q64 i⟩) q67 q71 :); (Transfer.doneBase q61 _ q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℤ) q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℕ) q75 :)
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q90 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 i)) q6 q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q89 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Port (q2 (q11.run i)) (Fin (q4 (q11.run i)))) (q13 : Rep q11.stage x q12) =>
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ (fun i => q4 (q11.run i)) q51 (Rep.reidx q5 q11) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Fin ρ.2)) q14 _ x _ q12 q52 q13 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ m _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q4 (q11.run i))) q51 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q14 _ x _ q12 q59 q13 :); have q87 := (fun (q15 : ShelfModel.Sample → ℤ)
        (q16 : Rep q11.stage z q15) => have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℤ) S z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q15 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q51
        (@Transfer.tr_std q11.stage Type ℤ)) q16) :); have q55 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (Arr S (fixed ℤ)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Fin ρ.2)) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) m) x) (iconst S z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q4 (q11.run i)⟩, q12 i⟩) (fun i x => q15 i) q53 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q50) _ q55 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ q15 q57 q16 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q78 :);
        have q80 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat (HFin m)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Port ρ.1.2 ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (HFin m)) x) (zShift m z)
        (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, Fin (q4 (q11.run i))⟩, q12 i⟩) (fun i => shiftM (q4 (q11.run i)) (q15 i)) q60 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S (HFin m) x (zShift m z)) _ q80 :);
        have q82 := (Transfer.tr_eq _ _ (hpShift x (iconst S z)) (hpInf x (zShift m z)) _ _ q56 q81 :); have q85 := (fun (q83 : ShelfModel.Sample) => @q0 (q2 (q11.run q83)) (q4 (q11.run q83)) (q12 q83) (q15 q83) :);
        (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q82 q85) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℤ) q87 :) :); (Transfer.discharge _ _ q14 _ _ q10 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :)
      exact Transfer.doneClose _ _ q94); clear S m hpShift_const x z; intro S m x z); rfl

end OAI.NumberTheory.RankCircuits.Pas
