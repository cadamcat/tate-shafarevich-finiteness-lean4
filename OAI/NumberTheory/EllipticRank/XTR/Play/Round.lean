-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Seat
public import OAI.NumberTheory.EllipticRank.XTR.Sigma

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {I : NSA.Obj.{0}}

def bucket (x : ℝˢ) : ℤˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℤ) (fun ρ => min (Nat.cast (delta% (delta% ρ.1).2) * Nat.cast (delta% (delta% ρ.1).2)) (max (-(Nat.cast (delta% (delta% ρ.1).2) * Nat.cast (delta% (delta% ρ.1).2))) ⌊Int.cast
    (Nat.cast (delta% (delta% ρ.1).2)) * (delta% ρ.2)⌋)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503500000)) x) (fixed ℤ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503500000) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503500000) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ =>
         ℤ) (fun ρ => min (Nat.cast ρ.1.2 * Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2 * Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2) * ρ.2⌋)) _ (fixed ℤ) _ q7 (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q8 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
       exact Transfer.doneClose _ _ q13))

def quant (v : Temp I) : IV I :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun ρ i => min (Nat.cast (delta% (delta% ρ.1).2) * Nat.cast (delta% (delta% ρ.1).2)) (max
    (-(Nat.cast (delta% (delta% ρ.1).2) * Nat.cast (delta% (delta% ρ.1).2))) ⌊Int.cast (Nat.cast (delta% (delta% ρ.1).2)) * (delta% ρ.2) i⌋)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => (delta% (delta% ρ.1).2) → ℝ)
    (Temp I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (QN 503500000)) v) (IV I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq23 := fun (qq1 : ShelfModel.Stage) => have qq21 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 503500000) qq2) => have qq19 := (fun (qq4 : ShelfModel.Sample → Type) (qq5 : Rep qq1 I qq4) =>
         have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
         (fun i => ℝ) qq6 (@Transfer.tr_std qq1 Type ℝ) :); have qq8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq7 :); have qq18 := (fun (qq9 : Reidx qq1) (qq10 : (i : ShelfModel.Sample) → qq4 (qq9.run i) → ℝ)
         (qq11 : Rep qq9.stage v qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq4 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq5 qq9) :);
         have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503500000) _ (fun i => qq2 (qq9.run i)) qq12 (Rep.reidx qq3 qq9) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
         (Temp I) _ v _ qq10 qq13 qq11 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) qq12 (@Transfer.tr_std qq9.stage Type ℤ) :);
         have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq15 :); have qq17 := (@Transfer.Prog.fits qq9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ i => min
         (Nat.cast ρ.1.2 * Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2 * Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2) * ρ.2 i⌋)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℝ) (Temp I) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (QN 503500000)) v) (IV I) (fun i => ⟨⟨⟨PUnit.unit, qq4 (qq9.run i)⟩, qq2
         (qq9.run i)⟩, qq10 i⟩) qq14 qq16 :); (Transfer.doneBase qq9.stage _ qq17 :) :); (Transfer.discharge _ _ (Temp I) _ _ qq8 qq18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq19 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq21 :)
       exact Transfer.doneClose _ _ qq23))

def point (v : IV I) : Temp I :=
  Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℤ)) × ℝ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ i => Int.cast ((delta% (delta% ρ.1).2) i) / (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℤ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℤ) (IV I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) v) (Q 503500000)) (Temp I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 503500000) q2) => have q19 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q6
         (@Transfer.tr_std q1 Type ℤ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℤ) (q11 : Rep q9.stage v q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → ℤ) (IV I) _ v _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Q 503500000) _ (fun i => q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q9.stage Type ℝ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage
         ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) × ℝ) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => Int.cast (ρ.1.2 i) / ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) (IV I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) v) (Q 503500000)) (Temp I) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q10 i⟩, q2
         (q9.run i)⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (IV I) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :)
       exact Transfer.doneClose _ _ q23))

def changeBy (v w : IV I) : IV I :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℤ)) × ((delta% (delta% ρ.1).2) → ℤ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun ρ i => (delta% (delta% ρ.1).2) i - (delta% ρ.2) i) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℤ)) (fun ρ => (delta% (delta% ρ.1).2) → ℤ) (IV I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℤ) (IV I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) v) w) (IV I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q4 (@Transfer.tr_std q1 Type ℤ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℤ) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q10
         (@Transfer.tr_std q7.stage Type ℤ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → ℤ)
         (q15 : Rep q13.stage w q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
         (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) (IV I) _ v _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℤ)
         (IV I) _ w _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q16 (@Transfer.tr_std q13.stage Type ℤ) :); have q20 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) × (ρ.1.2 → ℤ)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ i => ρ.1.2 i - ρ.2 i) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ρ.1.2 → ℤ) (IV I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) (IV I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) v) w) (IV I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q20 :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _
         (IV I) _ _ q12 q22 :) :); (Transfer.discharge _ _ (IV I) _ _ q6 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
       exact Transfer.doneClose _ _ q26))

@[simp] theorem quant_apply (v : Temp I) (i) : quant v i = bucket (v i) := by (suffices qqq0 : ∀ {I : Type} (capture : ℕ) (v : I → ℝ) (i : I), (fun i => min (Nat.cast capture * Nat.cast capture) (max
                                                                                 (-(Nat.cast capture * Nat.cast capture)) ⌊Int.cast (Nat.cast capture) * v i⌋)) i = min (Nat.cast capture * Nat.cast capture) (max
                                                                                 (-(Nat.cast capture * Nat.cast capture)) ⌊Int.cast (Nat.cast capture) * v i⌋) from (by
                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                  let qq6 := QN 503500000
                                                                                  have qq38 := fun (qq16 : ShelfModel.Stage) => have qq36 := (fun (qq17 : ShelfModel.Sample → ℕ) (qq18 : Rep qq16 qq6 qq17) => have qq34 := (fun
                                                                                    (qq19 : ShelfModel.Sample → Type) (qq20 : Rep qq16 I qq19) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ qq19
                                                                                    (@Transfer.Prog.models_empty qq16) qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i =>
                                                                                    ℝ) qq21 (@Transfer.tr_std qq16 Type ℝ) :); have qq23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq22 :); have qq33 := (fun
                                                                                    (qq24 : Reidx qq16) (qq25 : (i : ShelfModel.Sample) → qq19 (qq24.run i) → ℝ) (qq26 : Rep qq24.stage v qq25) => have qq27 := (Transfer.Prog.models_push _
                                                                                    (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq19 (qq24.run i)) (@Transfer.Prog.models_empty qq24.stage) (Rep.reidx qq20 qq24) :);
                                                                                    have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq6 _ (fun i => qq17 (qq24.run i)) qq27 (Rep.reidx qq18 qq24) :);
                                                                                    have qq29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Temp I) _ v _ qq25 qq28 qq26 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                    (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) qq27 (@Transfer.tr_std qq24.stage Type ℤ) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                    ρ.1.2 → ρ.2) _ _ qq30 :); have qq32 := (@Transfer.Prog.fits qq24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℝ)) (fun ρ => ρ.1.1.2 → ℤ)
                                                                                    (fun ρ i => min (Nat.cast ρ.1.2 * Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2 * Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2) * ρ.2 i⌋)) (Transfer.Prog.push
                                                                                    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℝ) (Temp I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
                                                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) qq6) v) (IV I) (fun i => ⟨⟨⟨PUnit.unit, qq19
                                                                                    (qq24.run i)⟩, qq17 (qq24.run i)⟩, qq25 i⟩) qq29 qq31 :); (Transfer.doneBase qq24.stage _ qq32 :) :); (Transfer.discharge _ _ (Temp I) _ _ qq23 qq33 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16 (Type 1) Type) qq34 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16 Type ℕ) qq36 :)
                                                                                  have qq59 := fun (qq47 : ShelfModel.Stage) => have qq57 := (fun (qq48 : ShelfModel.Sample → ℕ) (qq49 : Rep qq47 qq6 qq48) =>
                                                                                    have qq52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq6 _ qq48 (@Transfer.Prog.models_empty qq47) qq49 :); have qq55 := (fun
                                                                                    (qq50 : ShelfModel.Sample → ℝ) (qq51 : Rep qq47 (ieval v i) qq50) => have qq53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                                    (ieval v i) _ qq50 qq52 qq51 :); have qq54 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => min (Nat.cast ρ.1.2 * Nat.cast ρ.1.2) (max
                                                                                    (-(Nat.cast ρ.1.2 * Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2) * ρ.2⌋)) _ (fixed ℤ) _ qq53 (@Transfer.tr_std qq47 Type ℤ) :);
                                                                                    (Transfer.doneBase qq47 _ qq54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq47 Type ℝ) qq55 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq47 Type ℕ) qq57 :)
                                                                                  have qq79 := fun (qq1 : ShelfModel.Stage) => have qq77 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) =>
                                                                                    have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
                                                                                    have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) qq7 (@Transfer.tr_std qq1 Type ℝ) :);
                                                                                    have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq75 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 qq6 qq4) =>
                                                                                    have qq74 := (fun (qq10 : Reidx qq1) (qq11 : (i : ShelfModel.Sample) → qq2 (qq10.run i) → ℝ) (qq12 : Rep qq10.stage v qq11) => have qq72 := (fun
                                                                                    (qq13 : Reidx qq10.stage) (qq14 : (i : ShelfModel.Sample) → qq2 (qq10.run (qq13.run i))) (qq15 : Rep qq13.stage i qq14) =>
                                                                                    have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq10.run (qq13.run i)))
                                                                                    (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx (Rep.reidx qq3 qq10) qq13) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq6 _
                                                                                    (fun i => qq4 (qq10.run (qq13.run i))) qq39 (Rep.reidx (Rep.reidx qq5 qq10) qq13) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
                                                                                    (Temp I) _ v _ (fun i => qq11 (qq13.run i)) qq40 (Rep.reidx qq12 qq13) :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                    (Transfer.doneClose _ _ qq38) _ qq41 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) qq39
                                                                                    (@Transfer.tr_std qq13.stage Type ℤ) :); have qq44 := (@Transfer.Prog.models_push qq13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                                                                    (Arr I (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                    (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℤ)) (quant v) (fun i => ⟨⟨PUnit.unit, qq2 (qq10.run (qq13.run i))⟩, ℤ⟩) (fun i i_1 => min (Nat.cast
                                                                                    (qq4 (qq10.run (qq13.run i))) * Nat.cast (qq4 (qq10.run (qq13.run i)))) (max (-(Nat.cast (qq4 (qq10.run (qq13.run i))) * Nat.cast (qq4 (qq10.run
                                                                                    (qq13.run i))))) ⌊Int.cast (Nat.cast (qq4 (qq10.run (qq13.run i)))) * qq11 (qq13.run i) i_1⌋)) qq43 qq42 :); have qq45 := (Transfer.Prog.models_push _
                                                                                    (fun ρ => ρ.1.1.2) I _ i _ qq14 qq44 qq15 :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ) (quant v) i) _ qq45 :);
                                                                                    have qq60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq6 _ (fun i => qq4 (qq10.run (qq13.run i))) (@Transfer.Prog.models_empty qq13.stage)
                                                                                    (Rep.reidx (Rep.reidx qq5 qq10) qq13) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i =>
                                                                                    ℝ) qq39 (@Transfer.tr_std qq13.stage Type ℝ) :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ v _ (fun i => qq11
                                                                                    (qq13.run i)) qq61 (Rep.reidx qq12 qq13) :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ qq14 qq62 qq15 :);
                                                                                    have qq64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) v i) _ qq63 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                    (fixed ℝ) _ (ieval v i) _ (fun i => qq11 (qq13.run i) (qq14 i)) qq60 qq64 :); have qq66 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                    (Transfer.doneClose _ _ qq59) _ qq65 :); have qq67 := (Transfer.tr_eq _ _ (ieval (quant v) i) (bucket (ieval v i)) _ _ qq46 qq66 :); have qq70 := (fun
                                                                                    (qq68 : ShelfModel.Sample) => @qqq0 (qq2 (qq10.run (qq13.run qq68))) (qq4 (qq10.run (qq13.run qq68))) (qq11 (qq13.run qq68)) (qq14 qq68) :);
                                                                                    (Transfer.doneBase qq13.stage _ (Transfer.finish _ _ qq67 qq70) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq3 qq10) qq72 :) :);
                                                                                    (Transfer.discharge _ _ (Temp I) _ _ qq9 qq74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq75 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq77 :)
                                                                                  exact Transfer.doneClose _ _ qq79); clear I quant_apply v i; intro I capture v i); rfl
@[simp] theorem point_apply (v : IV I) (i) : point v i = v i / δ := by (suffices q0 : ∀ {I : Type} (v : I → ℤ) (capture : ℝ) (i : I), (fun i => Int.cast (v i) / capture) i = Int.cast (v i) / capture from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           let q12 := Q 503500000
                                                                           have q38 := fun (q16 : ShelfModel.Stage) => have q36 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q16 q12 q17) => have q34 := (fun
                                                                             (q19 : ShelfModel.Sample → Type) (q20 : Rep q16 I q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19
                                                                             (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q21
                                                                             (@Transfer.tr_std q16 Type ℤ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q33 := (fun (q24 : Reidx q16)
                                                                             (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → ℤ) (q26 : Rep q24.stage v q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ I _ (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q28 := (Transfer.Prog.models_push _
                                                                             (fun ρ => ρ.2 → ℤ) (IV I) _ v _ q25 q27 q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => q17 (q24.run i)) q28
                                                                             (Rep.reidx q18 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q27
                                                                             (@Transfer.tr_std q24.stage Type ℝ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q24.stage
                                                                             ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) × ℝ) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => Int.cast (ρ.1.2 i) / ρ.2) (Transfer.Prog.push
                                                                             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℤ) (IV I)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) v) q12) (Temp I) (fun i => ⟨⟨⟨PUnit.unit, q19
                                                                             (q24.run i)⟩, q25 i⟩, q17 (q24.run i)⟩) q29 q31 :); (Transfer.doneBase q24.stage _ q32 :) :); (Transfer.discharge _ _ (IV I) _ _ q23 q33 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q36 :)
                                                                           have q47 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (ieval v i)) δ
                                                                           have q48 := @hintCast._proof_1 ℝ Real.instIntCast (ieval v i)
                                                                           have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q4 (@Transfer.tr_std q1 Type ℤ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :);
                                                                             have q65 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℤ) (q9 : Rep q7.stage v q8) => have q63 := (fun (q10 : ShelfModel.Sample → ℝ)
                                                                             (q11 : Rep q7.stage q12 q10) => have q61 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i))) (q15 : Rep q13.stage i q14) =>
                                                                             have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
                                                                             (Rep.reidx (Rep.reidx q3 q7) q13) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ) (IV I) _ v _ (fun i => q8 (q13.run i)) q39 (Rep.reidx q9 q13) :);
                                                                             have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => q10 (q13.run i)) q40 (Rep.reidx q11 q13) :);
                                                                             have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q39 (@Transfer.tr_std q13.stage Type ℝ) :); have q44 := (@Transfer.Prog.models_push q13.stage
                                                                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                             (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℝ)) (point v) (fun i =>
                                                                             ⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, ℝ⟩) (fun i i_1 => Int.cast (q8 (q13.run i) i_1) / q10 (q13.run i)) q43 q42 :); have q45 := (Transfer.Prog.models_push _
                                                                             (fun ρ => ρ.1.1.2) I _ i _ q14 q44 q15 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) (point v) i) _ q45 :);
                                                                             have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q39 (@Transfer.tr_std q13.stage Type ℤ) :);
                                                                             have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) _ v _ (fun i => q8 (q13.run i)) q49 (Rep.reidx q9 q13) :);
                                                                             have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q14 q50 q15 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                                             (fixed ℤ) v i) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval v i) _ (fun i => q8 (q13.run i) (q14 i))
                                                                             (@Transfer.Prog.models_empty q13.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (ieval v i)) _ (fun i => Int.cast (q8
                                                                             (q13.run i) (q14 i))) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q53) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             ℝ) (fixed ℝ) _ δ _ (fun i => q10 (q13.run i)) q54 (Rep.reidx q11 q13) :); have q56 := (Transfer.tr_eq _ _ (ieval (point v) i) _ _ _ q46
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q55) :); have q59 := (fun (q57 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run q57))) (q8 (q13.run q57)) (q10
                                                                             (q13.run q57)) (q14 q57) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q61 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q63 :) :); (Transfer.discharge _ _ (IV I) _ _ q6 q65 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
                                                                           exact Transfer.doneClose _ _ q68); clear I point_apply v i; intro I v capture i); rfl
@[simp] theorem change_apply (v w : IV I) (i) : changeBy v w i = v i - w i := by (suffices q0 : ∀ {I : Type} (v w : I → ℤ) (i : I), (fun i => v i - w i) i = v i - w i from (by
                                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                                     have q44 := fun (q19 : ShelfModel.Stage) => have q42 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 I q20) =>
                                                                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q20 (@Transfer.Prog.models_empty q19) q21 :);
                                                                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q22 (@Transfer.tr_std q19 Type ℤ) :);
                                                                                       have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q41 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → q20
                                                                                       (q25.run i) → ℤ) (q27 : Rep q25.stage v q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20
                                                                                       (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                       (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q28 (@Transfer.tr_std q25.stage Type ℤ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                       ρ.1.2 → ρ.2) _ _ q29 :); have q40 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → q20 (q25.run (q31.run i)) → ℤ)
                                                                                       (q33 : Rep q31.stage w q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20 (q25.run
                                                                                       (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q21 q25) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ)
                                                                                       (IV I) _ v _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℤ)
                                                                                       (IV I) _ w _ q32 q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q34
                                                                                       (@Transfer.tr_std q31.stage Type ℤ) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :);
                                                                                       have q39 := (@Transfer.Prog.fits q31.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) × (ρ.1.2 → ℤ)) (fun ρ => ρ.1.1.2 → ℤ) (fun ρ i =>
                                                                                       ρ.1.2 i - ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℤ)) (fun ρ => ρ.1.2 → ℤ) (IV I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                       (fun ρ => ρ.2 → ℤ) (IV I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) v) w) (IV I) (fun i =>
                                                                                       ⟨⟨⟨PUnit.unit, q20 (q25.run (q31.run i))⟩, q26 (q31.run i)⟩, q32 i⟩) q36 q38 :); (Transfer.doneBase q31.stage _ q39 :) :); (Transfer.discharge _ _
                                                                                       (IV I) _ _ q30 q40 :) :); (Transfer.discharge _ _ (IV I) _ _ q24 q41 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q42 :)
                                                                                     have q53 := @instSubHy._proof_1 ℤ Int.instSub (ieval v i) (ieval w i)
                                                                                     have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                       (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q4 (@Transfer.tr_std q1 Type ℤ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                       ρ.1.2 → ρ.2) _ _ q5 :); have q70 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℤ) (q9 : Rep q7.stage v q8) =>
                                                                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                                                                       (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q10
                                                                                       (@Transfer.tr_std q7.stage Type ℤ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q69 := (fun
                                                                                       (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → ℤ) (q15 : Rep q13.stage w q14) => have q67 := (fun
                                                                                       (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q16.run i)))) (q18 : Rep q16.stage i q17) =>
                                                                                       have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run (q16.run i))))
                                                                                       (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q16) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℤ)
                                                                                       (IV I) _ v _ (fun i => q8 (q13.run (q16.run i))) q45 (Rep.reidx (Rep.reidx q9 q13) q16) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℤ)
                                                                                       (IV I) _ w _ (fun i => q14 (q16.run i)) q46 (Rep.reidx q15 q16) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q47 :);
                                                                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q45 (@Transfer.tr_std q16.stage Type ℤ) :);
                                                                                       have q50 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) (Transfer.Prog.push
                                                                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                       (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℤ)) (changeBy v w) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run (q16.run i)))⟩, ℤ⟩) (fun i i_1 =>
                                                                                       q8 (q13.run (q16.run i)) i_1 - q14 (q16.run i) i_1) q49 q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q17 q50 q18 :);
                                                                                       have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ) (changeBy v w) i) _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                       ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) _ v _ (fun i => q8 (q13.run (q16.run i))) q49 (Rep.reidx (Rep.reidx q9 q13) q16) :);
                                                                                       have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q17 q54 q18 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                                                       (fixed ℤ) v i) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval v i) _ (fun i => q8 (q13.run (q16.run i)) (q17 i))
                                                                                       (@Transfer.Prog.models_empty q16.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) _ w _ (fun i => q14
                                                                                       (q16.run i)) q49 (Rep.reidx q15 q16) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q17 q58 q18 :);
                                                                                       have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ) w i) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                                       (fixed ℤ) _ (ieval w i) _ (fun i => q14 (q16.run i) (q17 i)) q57 q60 :); have q62 := (Transfer.tr_eq _ _ (ieval (changeBy v w) i) _ _ _ q52
                                                                                       (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q61) :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run (q16.run q63)))) (q8 (q13.run
                                                                                       (q16.run q63))) (q14 (q16.run q63)) (q17 q63) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ _ _ _
                                                                                       (Rep.reidx (Rep.reidx q3 q7) q13) q67 :) :); (Transfer.discharge _ _ (IV I) _ _ q12 q69 :) :); (Transfer.discharge _ _ (IV I) _ _ q6 q70 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
                                                                                     exact Transfer.doneClose _ _ q73); clear I change_apply v w i; intro I v w i); rfl

theorem bucket_formula (x) :
    bucket x = min (δz*δz) (max (-(δz*δz)) (hfloor (δ*x))) := by
  rw [show δ = (δz : ℝˢ) by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             let q4 := Q 503500000
                             let q5 : (Hy ℝ) := hintCast (hnatCast (QN 503500000))
                             let q6 := Tropic.Op.sub q3 q4 q5
                             have q7 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                               (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q8 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)
                               (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                             have q9 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q7 q8
                             have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast (QN 503500000)) q4) (Tropic.X.NF.atom q3 (hnatCast (QN 503500000))) (Tropic.X.NF.atom q3 q4) q9
                             have q11 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q4) (@QN_cast _))
                             have q12 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))
                             have q13 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q13 q7 q12
                             have q15 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q11) q14
                             have q16 := Tropic.Op.aliasEq q3 q5 (hnatCast (QN 503500000)) (Cash.NSARules.int_nat (QN 503500000))
                             have q17 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup q3)))
                             have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                             have q19 := Tropic.X.NF.scale q3 (hnatCast (QN 503500000)) q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast
                               (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                               (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q16 (Tropic.X.NF.atom q3 (hnatCast
                               (QN 503500000))) q18
                             have q20 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                               (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q21 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                               (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                             have q22 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q20 q21
                             have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q5) (Tropic.X.NF.atom q3 q4) q19 q22
                             have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q4) (@QN_cast _))
                             have q25 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q24) q23 q14
                             have q26 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 q23) q25
                             have q27 := @Iff.mpr _ (Tropic.Good q3 false false q6) (Tropic.Op.eqSub q3 q4 q5) q26
                             exact Classical.byContradiction (fun (q1 : ¬δ = hintCast δz) => q1 q27))]
  (suffices q0 : ∀ (capture : ℕ) (x : ℝ), min (Nat.cast capture * Nat.cast capture) (max (-(Nat.cast capture * Nat.cast capture)) ⌊Int.cast (Nat.cast capture) * x⌋) = min (Nat.cast capture * Nat.cast capture) (max
     (-(Nat.cast capture * Nat.cast capture)) ⌊Int.cast (Nat.cast capture) * x⌋) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN 503500000
      have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q7 q4 q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q8 (@Transfer.Prog.models_empty q7) q9 :);
        have q15 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 x q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => min
        (Nat.cast ρ.1.2 * Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2 * Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2) * ρ.2⌋)) _ (fixed ℤ) _ q13 (@Transfer.tr_std q7 Type ℤ) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℕ) q17 :)
      let q21 := δz * δz
      let q22 := -q21
      let q23 : (Hy ℝ) := hintCast δz
      let q24 := hfloor (q23 * x)
      let q25 := max q22 q24
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q4) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ δz _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ δz _ (fun i => Nat.cast (q2 i)) q28 q27 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul δz δz) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q21 _ (fun i => Nat.cast (q2 i) * Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q30 :);
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt q21) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q22 _ (fun i => -(Nat.cast (q2 i) * Nat.cast (q2 i)))
        (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast δz) _ q28 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q23 _ (fun i => Int.cast
        (Nat.cast (q2 i))) (@Transfer.Prog.models_empty q1) q34 :); have q47 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 x q5) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _
        (@Transfer.Prog.models_push q1 _ _ _ _ x _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q5 q35 q6 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q23 x) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q23 * x) _ (fun i => Int.cast (Nat.cast (q2 i)) * q5 i)
        (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 (q23 * x)) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q24 _ (fun i => ⌊Int.cast (Nat.cast
        (q2 i)) * q5 i⌋) q33 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℤ Int.instMax q22 q24) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q25 _ (fun i => max (-(Nat.cast
        (q2 i) * Nat.cast (q2 i))) ⌊Int.cast (Nat.cast (q2 i)) * q5 i⌋) q31 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℤ Int.instMin q21 q25) _ q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => q0
        (q2 q44) (q5 q44) :); have q46 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (bucket x) _ _ _ q20 q43) q45 :); (Transfer.doneBase q1 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :)
      exact Transfer.doneClose _ _ q51); clear x; intro capture x); rfl

theorem bucket_bound (x) : |bucket x| ≤ δz*δz := by rw [bucket_formula]; (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := δz * δz
                                                                          let q3 := -q2
                                                                          let q4 := fixed ℝ
                                                                          let q5 := hfloor (δ * x)
                                                                          let q6 := max q3 q5
                                                                          let q7 := min q2 q6
                                                                          let q8 := |q7|
                                                                          have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q10 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                          have q11 := Tropic.X.Map.weak q10 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q8 q2
                                                                          let q12 : (Hy ℝ) := hintCast q3
                                                                          let q13 : (Hy ℝ) := hintCast q2
                                                                          have q14 := Tropic.Op.aliasEq q10 q12 (-q13) (Cash.NSARules.int_neg q2)
                                                                          let q15 : (Hy ℝ) := hintCast δz * hintCast δz
                                                                          have q16 := Tropic.Op.aliasEq q10 q13 q15 (Cash.NSARules.int_mul δz δz)
                                                                          let q17 : (Hy ℝ) := hintCast (hnatCast (QN 503500000))
                                                                          let q18 : (Hy ℝ) := hnatCast (QN 503500000)
                                                                          have q19 := Tropic.Op.aliasEq q10 q17 q18 (Cash.NSARules.int_nat (QN 503500000))
                                                                          have q20 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q18 (nat_lit 1) (@Cash.Proof.eps
                                                                            (NSA.Obj.El q4) (Tropic.X.NF.setup q10)))
                                                                          have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
                                                                          let q22 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q18 (nat_lit 1)
                                                                            (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10)))
                                                                          have q23 := Tropic.X.NF.scale q10 q18 q17 q22 q22 0 1 0 0 (@Eq.refl Bool true) q19 (Tropic.X.NF.atom q10 q18) q21
                                                                          have q24 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          have q25 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q18 _ _ _ 1 1 q24
                                                                          have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                                          let q27 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q18 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          let q28 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q27
                                                                          have q29 := Tropic.X.NF.mul q10 q17 q17 q15 q22 q22 q28 (@Eq.refl (NSA.Obj.El q4) q15) q23 q23 q26
                                                                          have q30 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27
                                                                          have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
                                                                          have q32 := Tropic.X.NF.scale q10 q15 q13 q28 q28 0 1 0 0 (@Eq.refl Bool true) q16 q29 q31
                                                                          have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let q34 := Tropic.Step.zero q10
                                                                          have q35 := Tropic.X.NF.sub _ q34 _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) _ _ (Tropic.Op.negRow q10 q13) (@Eq.refl (NSA.Obj.El q4) q34) q32 q33
                                                                          have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                                                                          let q37 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q27
                                                                          have q38 := Tropic.X.NF.scale q10 (-q13) q12 q37 q37 0 1 0 0 (@Eq.refl Bool true) q14 q35 q36
                                                                          let q39 := max q12 (hintCast q5)
                                                                          have q40 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let q41 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q39 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          let q42 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q41
                                                                          have q43 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q42
                                                                          have q44 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q40 q43
                                                                          have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q39 q12) (Tropic.X.NF.atom q10 q39) q38 q44
                                                                          let q46 : (Hy ℝ) := hintCast q8
                                                                          let q47 := Tropic.Op.sub q10 q46 q13
                                                                          have q48 := Tropic.X.D.good _ true q47 false _ _ q45 (Tropic.Op.maxX q10 q12 (hintCast q5))
                                                                          let q49 : (Hy ℝ) := hintCast q6
                                                                          let q50 := min q13 q49
                                                                          have q51 := Tropic.Op.aliasEq q10 q49 q39 (Cash.NSARules.int_max q3 q5)
                                                                          have q52 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q41
                                                                          have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
                                                                          have q54 := Tropic.X.NF.scale q10 q39 q49 q42 q42 0 1 0 0 (@Eq.refl Bool true) q51 (Tropic.X.NF.atom q10 q39) q53
                                                                          let q55 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q50 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          have q56 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q57 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q56 q43
                                                                          have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q49 q50) q54 (Tropic.X.NF.atom q10 q50) q57
                                                                          let q60 := Tropic.Step.two q10
                                                                          let q61 := Q 503500000
                                                                          let q62 := Tropic.Op.mul q10 q61 q61
                                                                          let q63 := Tropic.Op.sub q10 q13 q50
                                                                          have q66 := fun (q64 : Tropic.Good q10 false false q61) => @Iff.mp (0 < q61) (¬Tropic.Good q10 true true q61) (Tropic.Op.ltNot q10 q34 q61) (@And.left _ _
                                                                            (@Q_large _)) (Tropic.Step.of_zero q10 q61 true q64)
                                                                          let q68 := Tropic.Op.sub q10 q39 q12
                                                                          have q71 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28
                                                                          have q72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q56 q71
                                                                          have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q13 q50) q32 (Tropic.X.NF.atom q10 q50) q72
                                                                          have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q30 rfl
                                                                          have q75 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q55
                                                                          have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q75 (@Eq.refl Bool true)
                                                                          let q77 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q27
                                                                          let q78 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q55
                                                                          have q79 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q77 q78
                                                                          have q80 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q74 q76 q79
                                                                          let q82 : (Hy ℝ) := hintCast q7
                                                                          have q83 := Tropic.Op.aliasEq q10 q82 q50 (Cash.NSARules.int_min q2 q6)
                                                                          have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                                                          let q85 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q55
                                                                          have q86 := Tropic.X.NF.scale q10 q50 q82 q85 q85 0 1 0 0 (@Eq.refl Bool true) q83 (Tropic.X.NF.atom q10 q50) q84
                                                                          have q87 := Tropic.X.NF.sub _ q34 _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) _ _ (Tropic.Op.negRow q10 q82) (@Eq.refl (NSA.Obj.El q4) q34) q86 q56
                                                                          let q88 := |q82|
                                                                          let q89 := Tropic.Op.neg q10 q82
                                                                          have q90 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let q91 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q88 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          let q92 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q91
                                                                          have q93 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q92
                                                                          have q94 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q90 q93
                                                                          have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q88 q89) (Tropic.X.NF.atom q10 q88) q87 q94
                                                                          have q97 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q56 q93
                                                                          have q98 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q88 q82) (Tropic.X.NF.atom q10 q88) q86 q97
                                                                          have q99 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q100 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          let q101 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q55
                                                                          let q102 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q91
                                                                          have q103 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q101 q92 q85 q102 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                                                                            (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q56 q99 q100
                                                                          have q105 := Tropic.X.D.good _ true q47 false _ _ q73 (Tropic.Op.minX q10 q13 q49)
                                                                          have q106 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q102
                                                                          have q107 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q85 q102 q101 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q102 q56 q106
                                                                          have q108 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28 q102
                                                                          have q109 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28 q101 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q85 q102) q102
                                                                            (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28 q102) q107 q108
                                                                          have q110 := Tropic.Op.aliasEq q10 q46 q88 (Cash.NSARules.int_abs q7)
                                                                          have q111 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q91
                                                                          have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 (@Eq.refl Bool true)
                                                                          have q113 := Tropic.X.NF.scale q10 q88 q46 q92 q92 0 1 0 0 (@Eq.refl Bool true) q110 (Tropic.X.NF.atom q10 q88) q112
                                                                          have q114 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q33 q93
                                                                          have q115 := Tropic.X.NF.sub q10 q46 q13 q47 q92 q28 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q37 q92) (Tropic.Op.subRow q10 q46 q13) q113 q32 q114
                                                                          have q116 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q117 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28 q102 q37 q92 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                                                                            (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q40 q116 q100
                                                                          have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q75 rfl
                                                                          have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q111 rfl
                                                                          let q128 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q55
                                                                          let q129 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q91
                                                                          have q130 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q128 q129
                                                                          have q131 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q126 q127 q130
                                                                          have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q55 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                          have q134 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q129
                                                                          have q135 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q128 q129 q78 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q129 q133 q134
                                                                          have q136 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q77 q129
                                                                          have q137 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q77 q78 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q128 q129) q129
                                                                            (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q77 q129) q135 q136
                                                                          have q142 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q30 rfl
                                                                          have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q111 rfl
                                                                          let q144 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q91
                                                                          have q145 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q77 q144
                                                                          have q146 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q142 q143 q145
                                                                          let q147 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q61 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          have q148 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q147
                                                                          have q149 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q18 _ _ _ 1 q148
                                                                          have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q149 rfl
                                                                          let q151 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q18 (nat_lit 1) q147
                                                                          let q152 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q151
                                                                          have q153 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q152 q28
                                                                          have q154 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q150 q26 q153
                                                                          let q155 := Tropic.Op.sub q10 q18 q61
                                                                          let q156 := Tropic.Op.mul q10 q18 q155
                                                                          have q157 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q158 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q22
                                                                          have q159 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q157 q158
                                                                          have q160 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q18 q61) (Tropic.X.NF.atom q10 q18) (Tropic.X.NF.atom q10 q61) q159
                                                                          have q161 := Tropic.X.NF.mul _ q18 _ q156 _ _ _ (@Eq.refl (NSA.Obj.El q4) q156) (Tropic.X.NF.atom q10 q18) q160 q154
                                                                          have q162 := Tropic.Step.prod_right _ q18 _ q156 rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q18 q61) (@QN_cast _))
                                                                          have q163 := Tropic.X.D.good _ _ q62 _ _ _ q161 (Tropic.Step.of_zero _ _ false q162)
                                                                          have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
                                                                          have q165 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q151
                                                                          have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q165 (@Eq.refl Bool true)
                                                                          let q167 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q151
                                                                          have q168 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q27) q167
                                                                          have q169 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q164 q166 q168
                                                                          have q170 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q61 _ _ _ 1 1 q24
                                                                          have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                                                                          have q172 := @Cash.Proof.epsR (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q147
                                                                          have q173 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q18 _ _ _ 1 q172
                                                                          have q174 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q173 rfl
                                                                          let q175 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q10))
                                                                          let q176 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q175
                                                                          have q177 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q176 q152
                                                                          have q178 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q171 q174 q177
                                                                          have q179 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q176 q28
                                                                          have q180 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q151 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q181 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q176 q28) q167
                                                                          have q182 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q179 q180 q181
                                                                          have q183 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q178 q154 q182
                                                                          have q184 := @Eq.refl (NSA.Obj.El q4) (Tropic.Op.mul q10 q155 q155)
                                                                          have q185 := @Iff.mp _ (Tropic.Good q10 false false q155) (Tropic.Op.eqSub q10 q18 q61) (QN_cast 503500000)
                                                                          have q186 := Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left _ _ _ _ q184 q185)
                                                                          have q187 := Tropic.X.D.good _ _ q62 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q160 q160 q183) q186
                                                                          have q188 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q151 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q189 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q189 q40 q100
                                                                          have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q190 q188 q100
                                                                          have q192 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let q193 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q175
                                                                          have q194 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q28
                                                                          have q195 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q192 q194
                                                                          have q196 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q28)
                                                                          have q197 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q195 q188 q196
                                                                          have q198 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q163 q169) (Tropic.X.D.negate _ _ _ _ _ q187 q191) q197
                                                                          have q199 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                                                                          let q200 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q27
                                                                          have q201 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q200
                                                                          have q202 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q199 q201
                                                                          have q203 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q200) q144
                                                                          have q204 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q202 q203
                                                                          have q206 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                          have q207 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193
                                                                          have q208 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q200 q77 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q193 q206 q207
                                                                          have q209 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q91 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                          have q210 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q77 q129 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q200) q144 q193
                                                                            (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q193 q208 q209 q207
                                                                          have q212 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q213 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                                                                          have q214 := Tropic.X.NF.mul _ q61 q61 q62 _ _ _ rfl (Tropic.X.NF.atom q10 q61) (Tropic.X.NF.atom q10 q61) q213
                                                                          have q220 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          let q221 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q41
                                                                          have q222 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q42 q101 q221 q85 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                                                                            (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q220 q56 q100
                                                                          have q224 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q90 q99 q100
                                                                          have q227 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q101
                                                                          have q228 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q101 q102 q92 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q101 q116 q227
                                                                          have q229 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q37 q101
                                                                          have q230 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q37 q92 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q101 q102) q101
                                                                            (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q37 q101) q228 q229
                                                                          have q231 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q37
                                                                          have q232 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q37)
                                                                          have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q231 q90 q232
                                                                          have q235 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q236 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q37 q42 q28 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                                                                            (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q235 q33 q100
                                                                          have q242 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q52 rfl
                                                                          let q243 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q41
                                                                          have q244 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q77
                                                                          have q245 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q242 q74 q244
                                                                          have q248 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q27 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q249 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q37
                                                                          have q250 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q77 q77 q37 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q37) q248 q249
                                                                          have q251 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q37) q78
                                                                          have q252 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q250 q251
                                                                          have q253 := Tropic.X.D.good _ true q62 false _ _ q58 (Tropic.Op.minY q10 q13 q49)
                                                                          have q254 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q52 rfl
                                                                          have q255 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q75 rfl
                                                                          let q256 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q41
                                                                          have q257 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q256 q128
                                                                          have q258 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q254 q255 q257
                                                                          have q259 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q256 q193
                                                                          let q260 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q256
                                                                          have q261 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q260 q28
                                                                          have q262 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q259 q261
                                                                          have q263 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q260 q28) q128
                                                                          have q264 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q262 q263
                                                                          have q265 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q253 q258) q198 q264
                                                                          have q266 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q41 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                          have q267 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q193 q256 q243 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q193 q266 q207
                                                                          have q268 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q37 q260 q28 q193 (@Cash.Proof.z (NSA.Obj.El q4)
                                                                            (Tropic.X.NF.setup q10)) q193 q267 q33 q207
                                                                          have q269 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q243 q37) q78 (@Cash.Proof.node
                                                                            (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q260 q28) q128 q193 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q10)) q193 q268 q133 q207
                                                                          have q278 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q90 q106
                                                                          have q279 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q102
                                                                          have q280 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q85 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q101 q102) q102
                                                                            (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q102) q278 q279
                                                                          have q281 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28
                                                                          have q282 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q220 q281
                                                                          have q283 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q221 q102 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q42 q28) q28
                                                                            (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q28 q102) q282 q108
                                                                          have q286 := fun (q1 : ¬q8 ≤ q2) => have q120 := (fun (q96 : ¬Tropic.Cmp q10 q60 q47 (Tropic.Op.sub q10 q88 q82)) => have q104 := (Tropic.X.D.negate _ _ _ _ _
                                                                            (Tropic.X.D.small _ true _ true _ _ q98 q96) q103 :); have q118 := (Tropic.X.D.doneNeg q10 true q47 (@Cash.Proof.node (NSA.Obj.El q4)
                                                                            (Tropic.X.NF.setup q10) q28 q102) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q37 q92) (Tropic.X.D.plus _ _ _ _ _ _ q105 q104 q109) q115 q117 :);
                                                                            have q119 := (@Iff.mpr _ (Tropic.Good q10 true true q47) q11 q118 :); (q1 q119 :) :); have q123 := (fun (q121 : Tropic.Good q10 false false q47) =>
                                                                            have q122 := (@Iff.mpr _ (Tropic.Good q10 true true q47) q11 (Tropic.Step.of_zero _ _ true q121) :); (q1 q122 :) :); have q124 := (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q120) q123 :); have q125 := (Tropic.Step.of_zero _ (Tropic.Op.sub q10 q88 q89) true (Tropic.Op.maxComp q10 q82 q89 q124) :);
                                                                            have q132 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q62 _ _ _ q95 q125) q131 :); have q140 := (fun (q138 : ¬Tropic.Good q10 true false q47) => q1
                                                                            (@Iff.mpr _ _ q11 (@Tropic.Step.sign_cover q10 q47 q138)) :); have q141 := (Tropic.X.D.good _ _ q62 _ _ _ q115 (Classical.byContradiction q140) :);
                                                                            have q205 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q141 q146) q198 q204 :); have q217 := (fun (q70 : ¬Tropic.Cmp q10 q60 q62 q63) =>
                                                                            have q81 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q73 q70) q80 :); have q211 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                            (Tropic.X.D.plus _ _ _ _ _ _ q81 q132 q137) q205 q210 :); have q215 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q10 q61 q62 rfl)
                                                                            (Tropic.X.D.doneNeg _ _ _ _ _ q211 q214 q212) :); (Tropic.Step.prod_nz q10 q61 q61 q62 (@Eq.refl (NSA.Obj.El q4) q62) q66 q66 q215 :) :);
                                                                            have q218 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q217) (Tropic.Step.prod_nz q10 q61 q61 q62 rfl q66 q66) :);
                                                                            have q219 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 q13 q49 q218) :); have q223 := (Tropic.X.D.negate _ _ _ _ _
                                                                            (Tropic.X.D.good _ _ q68 _ _ _ q58 q219) q222 :); have q225 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q68 _ _ _ q95 q125) q224 :);
                                                                            have q226 := (Tropic.X.D.good _ _ q68 _ _ _ q115 (Classical.byContradiction q140) :); have q234 := (Tropic.X.D.plus _ _ _ _ _ _ q223
                                                                            (Tropic.X.D.plus _ _ _ _ _ _ q225 q226 q230) q233 :); have q237 := (Tropic.X.D.doneNeg q10 true q68 (@Cash.Proof.node (NSA.Obj.El q4)
                                                                            (Tropic.X.NF.setup q10) q221 q37) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q10) q42 q28) q234 q45 q236 :); have q238 := (fun
                                                                            (q69 : ¬Tropic.Good q10 true true q68) => q69 q237 :); have q239 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q10 q12 (hintCast q5))
                                                                            (Classical.byContradiction q238) :); have q241 := (fun (q67 : Tropic.Cmp q10 q60 q62 q68) => Tropic.Step.cmp_link _ _ _ _ q67
                                                                            (Tropic.Step.prod_nz q10 q61 q61 q62 rfl q66 q66) q239 :); have q246 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q45 q241) q245 :);
                                                                            have q273 := (fun (q59 : ¬Tropic.Cmp q10 q60 q62 q63) => have q247 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q73 q59) q80 :);
                                                                            have q270 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q246 q247 q252) q265 q269 :); have q271 := (Tropic.Step.sign_zero _ _
                                                                            (Tropic.Step.square q10 q61 q62 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q270 q214 q212) :); (Tropic.Step.prod_nz q10 q61 q61 q62 (@Eq.refl
                                                                            (NSA.Obj.El q4) q62) q66 q66 q271 :) :); have q274 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q273)
                                                                            (Tropic.Step.prod_nz q10 q61 q61 q62 rfl q66 q66) :); have q275 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 q13 q49 q274) :);
                                                                            have q276 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q47 _ _ _ q58 q275) q222 :); have q277 := (Tropic.X.D.negate _ _ _ _ _
                                                                            (@Tropic.X.D.good q10 _ q47 _ _ _ q95 q125) q224 :); have q284 := (Tropic.X.D.plus _ _ _ _ _ _ q48 (Tropic.X.D.plus _ _ _ _ _ _ q276 q277 q280) q283 :);
                                                                            have q285 := (@Iff.mpr _ (Tropic.Good q10 true true q47) q11 (Tropic.X.D.doneNeg _ _ _ _ _ q284 q115 q117) :); (q1 q285 :)
                                                                          exact Classical.byContradiction q286)

theorem bucket_close {x} (m : accuracy.Mod x) :
    x =ₐ[accuracy.v] bucket x / δ := by rw [bucket_formula]; (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := fixed ℝ
                                                              let q3 := δz * δz
                                                              let q4 := -q3
                                                              let q5 := δ * x
                                                              let q6 := max q4 (hfloor q5)
                                                              let q7 : (Hy ℝ) := hintCast (min q3 q6)
                                                              let q8 := q7 / δ
                                                              have q9 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
                                                              have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q11 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                              let q12 := Q 503000000
                                                              let q13 := Q 503500000
                                                              let q14 := Tropic.Step.one q11
                                                              have q15 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q14) (@Iff.refl _) (Q_gap q9)
                                                              let q17 := Scale.v (QS 503000000)
                                                              let q18 := x - q8
                                                              let q21 := Tropic.Step.zero q11
                                                              have q23 := fun (q20 : Tropic.Good q11 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q11 true true q12) (Tropic.Op.ltNot q11 q21 q12) (@And.left _ _ (@Q_large _))
                                                                (Tropic.Step.of_zero q11 q12 true q20)
                                                              have q24 := Tropic.Step.cmp_link q11 q17 q12 q14 (@And.right _ _ (@QS_cmp _)) q23
                                                              let q27 := Tropic.Op.inv q11 q13
                                                              have q29 := fun (q26 : ¬Tropic.Good q11 true false q27) => @Iff.mp (0 < q13) (¬Tropic.Good q11 true true q13) (Tropic.Op.ltNot q11 q21 q13) (@And.left _ _ (@Q_large _))
                                                                (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q13 q27 rfl _ _) (@Tropic.Step.sign_cover q11 q27 q26))
                                                              have q30 := Iff.mp (@Tropic.Step.inv_good q11 q13 _ rfl _ _) (Classical.byContradiction q29)
                                                              let q34 := Tropic.Op.mul q11 q13 q13
                                                              let q35 : (Hy ℝ) := hintCast q4
                                                              let q36 : (Hy ℝ) := hintCast q3
                                                              have q37 := Tropic.Op.aliasEq q11 q35 (-q36) (Cash.NSARules.int_neg q3)
                                                              let q38 : (Hy ℝ) := hintCast δz * hintCast δz
                                                              have q39 := Tropic.Op.aliasEq q11 q36 q38 (Cash.NSARules.int_mul δz δz)
                                                              let q40 : (Hy ℝ) := hintCast (hnatCast (QN 503500000))
                                                              let q41 : (Hy ℝ) := hnatCast (QN 503500000)
                                                              have q42 := Tropic.Op.aliasEq q11 q40 q41 (Cash.NSARules.int_nat (QN 503500000))
                                                              have q43 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q41 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11)))
                                                              have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
                                                              let q45 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q41 (nat_lit 1) (@Cash.Proof.eps
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                                                              have q46 := Tropic.X.NF.scale q11 q41 q40 q45 q45 0 1 0 0 (@Eq.refl Bool true) q42 (Tropic.X.NF.atom q11 q41) q44
                                                              have q47 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              have q48 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q41 _ _ _ 1 1 q47
                                                              have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                              let q50 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q41 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              let q51 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q50
                                                              have q52 := Tropic.X.NF.mul q11 q40 q40 q38 q45 q45 q51 (@Eq.refl (NSA.Obj.El q2) q38) q46 q46 q49
                                                              have q53 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q50
                                                              have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 (@Eq.refl Bool true)
                                                              have q55 := Tropic.X.NF.scale q11 q38 q36 q51 q51 0 1 0 0 (@Eq.refl Bool true) q39 q52 q54
                                                              have q56 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q57 := Tropic.X.NF.sub _ q21 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) _ _ (Tropic.Op.negRow q11 q36) (@Eq.refl (NSA.Obj.El q2) q21) q55 q56
                                                              have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
                                                              let q59 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q50
                                                              have q60 := Tropic.X.NF.scale q11 (-q36) q35 q59 q59 0 1 0 0 (@Eq.refl Bool true) q37 q57 q58
                                                              let q61 : (Hy ℝ) := hintCast (hfloor q5)
                                                              let q62 := max q35 q61
                                                              have q63 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q64 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              let q65 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q64
                                                              have q66 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q65
                                                              have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q63 q66
                                                              have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q62 q35) (Tropic.X.NF.atom q11 q62) q60 q67
                                                              let q70 := Tropic.Step.two q11
                                                              let q71 := Tropic.Op.sub q11 q62 q35
                                                              have q72 := Tropic.Step.prod_nz q11 q13 q13 q34 rfl (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                              let q74 := Tropic.Op.mul q11 q13 q18
                                                              let q75 := Tropic.Step.cost q11 q17
                                                              let q76 := Tropic.Op.sub q11 q61 q5
                                                              let q77 := Tropic.Op.mul q11 q27 q76
                                                              let q78 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q14) (Tropic.fork q11 1 (fun h => q12) fun h =>
                                                                                                  Tropic.Step.cost q11 q12)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q13) fun h => q27) (Tropic.fork q11 5 (fun h => q7) fun h => q8)))
                                                                                                  (Tropic.fork q11 10 (Tropic.fork q11 8 (Tropic.fork q11 7 (fun h => q18) fun h => q74) (Tropic.fork q11 9 (fun h => q34) fun h => q75))
                                                                (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q17) fun h => q76) (Tropic.fork q11 13 (fun h => q77) fun h => x))) }
                                                              have q79 := Tropic.spot_intro q11 q78 2 (Tropic.Step.cost q11 q12) 23 rfl rfl
                                                              let q80 := Tropic.Mag.join q11 q70 q12
                                                              have q81 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q80)
                                                              have q82 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q80)
                                                              have q83 := Tropic.Mag.weak _ _ _ q70 _ _ (Tropic.spot_intro q11 q78 1 q12 23 rfl rfl) _ _ q79 (Tropic.Step.cost_lb q11 q12) q23 q82
                                                              have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q79 q81) _ q83
                                                              have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q14 23 rfl rfl))) _ q84
                                                              have q86 := @Iff.mp _ (¬Tropic.Cmp q11 q70 q12 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                              have q87 := Tropic.checked q11 q78 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
                                                              have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 1 q12 23 rfl rfl) q86 q24 _ q85 q87
                                                              have q89 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 4 q27 23 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q27)
                                                                (Tropic.Step.cmp_z _ _ _ _ q15)
                                                              let q92 : (Hy ℝ) := hintCast q6
                                                              let q93 := min q36 q92
                                                              let q94 := Tropic.Op.sub q11 q36 q93
                                                              let q96 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              have q97 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q96
                                                              have q98 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) x _ _ _ 1 q97
                                                              have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                                                              let q100 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q96
                                                              let q101 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              let q102 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q101
                                                              let q103 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x (nat_lit 1) q96
                                                              let q104 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q103
                                                              have q105 := Tropic.X.NF.mul q11 q13 x q5 q100 q102 q104 (@Eq.refl (NSA.Obj.El q2) q5) (Tropic.X.NF.atom q11 q13) (Tropic.X.NF.atom q11 x) q99
                                                              have q106 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              let q107 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q61 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              let q108 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q107
                                                              have q109 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q108
                                                              have q110 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q106 q109
                                                              have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q61 q5) (Tropic.X.NF.atom q11 q61) q105 q110
                                                              let q112 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q27 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              have q113 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q112
                                                              have q114 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q13 _ _ _ 1 q113
                                                              have q115 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) x _ _ _ 1 q114
                                                              have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 (@Eq.refl Bool true)
                                                              have q117 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q61 _ _ _ 1 q113
                                                              have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                                              let q119 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q13 (nat_lit 1) q112
                                                              let q120 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x (nat_lit 1) q119
                                                              let q121 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q120
                                                              let q122 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q61 (nat_lit 1) q112
                                                              let q123 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q122
                                                              have q124 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q121 q123
                                                              have q125 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q116 q118 q124
                                                              have q126 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl (Tropic.X.NF.atom q11 q27) q111 q125
                                                              have q128 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl)
                                                              have q129 := Tropic.Mag.ofUnit _ _ q80 _ (Tropic.Mag.negUnit _ _ _ q128)
                                                              have q131 := Tropic.Mag.ofUnit _ _ q70 _ (Tropic.Mag.negUnit _ _ _ q128)
                                                              have q134 := fun (q132 : Tropic.Good q11 false false q75) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q132)
                                                              have q139 := fun (q130 : Tropic.Cmp q11 q70 q75 q14) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q78 10 q75 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) q130 q134 (Tropic.Mag.rootMark q11 q70) :); have q136 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                (Tropic.spot_intro q11 q78 10 q75 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q131 _ q135) (@Tropic.checked q11 q78 _ 23 rfl (@Eq.refl Bool true)) :);
                                                                have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q78 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) (@And.right _ _
                                                                (@QS_cmp _)) q23 q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q11 q78 1 q12 23 rfl rfl) q86 q24 _ q137 (@Tropic.checked q11 q78 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q138 :)
                                                              have q140 := Tropic.Mag.weak q11 q78 q80 q70 q75 (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q11 q78 10 q75 23 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 23 11))
                                                                (Tropic.spot_intro q11 q78 11 q17 23 rfl rfl) (Tropic.Step.cost_ub _ _ q139) q134 q82
                                                              have q141 := Tropic.Step.cmp_link _ q70 _ _ (Tropic.Step.cost_ub _ _ q139) q134
                                                              have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q78 11 q17 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) q141 q81
                                                              have q143 := Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
                                                              have q144 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q78 10 q75 23 rfl rfl) _ q143 (@Tropic.checked q11 q78 _ 23 rfl (@Eq.refl Bool true))
                                                              have q151 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q153 := q61 + 1
                                                              have q155 := fun (q152 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q153 q5)) => Iff.mp (Tropic.Op.ltNot q11 q5 q153) (@And.right _ _ (@Cash.NSARules.hyper_floor q5))
                                                                (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q153 q5) (@Tropic.Step.sign_cover q11 _ q152))
                                                              let q156 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              have q157 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q108 q156
                                                              have q158 := Tropic.X.NF.add _ q61 q14 q153 _ _ _ (@Eq.refl (NSA.Obj.El q2) q153) (Tropic.X.NF.atom q11 q61) (Tropic.X.NF.one q11) q157
                                                              have q159 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q156 q108
                                                              let q160 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q103
                                                              have q161 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q156 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q160 q108) q104 q108 (@Cash.Proof.node
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q156 q108) q110 q159
                                                              have q162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q153 q5) q158 q105 q161
                                                              have q163 := Tropic.X.D.good _ _ q76 _ _ _ q162 (Classical.byContradiction q155)
                                                              have q164 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q165 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q160 q108)
                                                              have q166 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q164 q165
                                                              have q180 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q181 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q182 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              let q183 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q122
                                                              let q184 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q120
                                                              have q185 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q123 q121 q183 q184 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q180 q181 q182
                                                              have q187 := Tropic.Op.aliasEq q11 q92 q62 (Cash.NSARules.int_max q4 (hfloor q5))
                                                              have q188 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q64
                                                              have q189 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 (@Eq.refl Bool true)
                                                              have q190 := Tropic.X.NF.scale q11 q62 q92 q65 q65 0 1 0 0 (@Eq.refl Bool true) q187 (Tropic.X.NF.atom q11 q62) q189
                                                              let q191 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q93 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              have q192 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q193 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q192 q66
                                                              have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q92 q93) q190 (Tropic.X.NF.atom q11 q93) q193
                                                              have q195 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q112
                                                              have q196 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q62 _ _ _ 1 q195
                                                              have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 (@Eq.refl Bool true)
                                                              have q198 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q93 _ _ _ 1 q195
                                                              have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q198 rfl
                                                              let q200 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q62 (nat_lit 1) q112
                                                              let q201 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q200
                                                              let q202 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q93 (nat_lit 1) q112
                                                              let q203 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q202
                                                              have q204 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q201 q203
                                                              have q205 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q197 q199 q204
                                                              have q206 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q194 (Tropic.X.NF.atom q11 q27) q205
                                                              have q208 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q183 q203
                                                              let q209 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q183
                                                              have q210 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q209 q184
                                                              have q211 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q208 q210
                                                              have q212 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q209 q184) q201
                                                              have q213 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q211 q212
                                                              have q214 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q11 (Tropic.Op.sub q11 q62 q61) q27)
                                                              have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q216 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q65 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q107) q108 (@Cash.Proof.z
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q65 q215 q66
                                                              have q217 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q62 q61) (Tropic.X.NF.atom q11 q62) (Tropic.X.NF.atom q11 q61) q216
                                                              have q218 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q61 _ _ _ 1 q195
                                                              have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q218 rfl
                                                              have q220 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q201 q183
                                                              have q221 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q65 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q107) (@Cash.Proof.leaf
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q112) q201 q183 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q183 q201) q197 q219 q220
                                                              have q222 := Tropic.X.NF.mul _ _ _ _ _ _ _ q214 q217 (Tropic.X.NF.atom q11 q27) q221
                                                              have q224 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q225 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q226 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q183 q201 q123 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q200) (@Cash.Proof.z
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q224 q225 q182
                                                              let q227 := Tropic.Op.mul q11 q13 q27
                                                              have q228 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q13 _ _ _ 1 q195
                                                              have q229 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
                                                              have q230 := Tropic.X.NF.mul _ q13 _ q227 _ _ _ (@Eq.refl (NSA.Obj.El q2) q227) (Tropic.X.NF.atom q11 q13) (Tropic.X.NF.atom q11 q27) q229
                                                              have q231 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q119)
                                                              have q232 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q164 q231
                                                              have q233 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q227 q14) q230 (Tropic.X.NF.one q11) q232
                                                              have q234 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q101
                                                              have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q234 rfl
                                                              have q236 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q119
                                                              have q237 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x q119 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q119 1 q236
                                                              have q238 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 (@Eq.refl Bool true)
                                                              let q239 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q101
                                                              have q240 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q239 q184
                                                              have q241 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q119) q102 q239 q184 (@Cash.Proof.node (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11) q239 q184) q235 q238 q240
                                                              have q242 := Tropic.X.clearEq q11 q13 q27 q102 rfl (Tropic.Step.cmp_z _ _ _ _ q15)
                                                              have q243 := Tropic.X.D.good _ false q18 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q233 rfl q241) q242
                                                              have q244 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q245 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q246 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q239 q184 q102 q121 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q244 q245 q182
                                                              have q247 := Tropic.X.D.negate q11 false q18 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q239 q184) (@Cash.Proof.node (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11) q102 q121) q243 q246
                                                              have q248 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q123 q102
                                                              let q249 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q123 q102
                                                              have q250 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q249 q121
                                                              have q251 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q248 q250
                                                              have q252 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q249 q121) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q200)
                                                              have q253 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q251 q252
                                                              have q255 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q102
                                                              have q256 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q224 q255
                                                              have q257 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q102
                                                              have q258 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q183 q249 q102 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q102) q256 q257
                                                              have q259 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q102)
                                                              have q260 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q258 q245 q259
                                                              have q261 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q260 q225 q259
                                                              have q263 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
                                                              have q264 := Tropic.Op.aliasEq q11 q7 q93 (Cash.NSARules.int_min q3 q6)
                                                              have q265 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q191
                                                              have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 (@Eq.refl Bool true)
                                                              let q267 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q191
                                                              have q268 := Tropic.X.NF.scale q11 q93 q7 q267 q267 0 1 0 0 (@Eq.refl Bool true) q264 (Tropic.X.NF.atom q11 q93) q266
                                                              have q269 := Tropic.X.NF.mul _ q7 _ q8 _ _ _ (Tropic.Op.divRow q11 q7 q13) q268 (Tropic.X.NF.atom q11 q27) q263
                                                              have q270 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q271 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q102 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q202) (@Cash.Proof.z
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q102 q270 q255
                                                              have q272 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 x q8) (Tropic.X.NF.atom q11 x) q269 q271
                                                              have q277 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q51
                                                              have q278 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q192 q277
                                                              have q279 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q36 q93) q55 (Tropic.X.NF.atom q11 q93) q278
                                                              have q280 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q63 q192 q182
                                                              have q282 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q283 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q191
                                                              have q285 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q59
                                                              have q286 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q282 q285
                                                              have q287 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q96
                                                              have q288 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q41 _ _ _ 1 q287
                                                              have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q288 rfl
                                                              let q290 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q41 (nat_lit 1) q96
                                                              let q291 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q290
                                                              have q292 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q291 q51
                                                              have q293 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q289 q49 q292
                                                              let q294 := Tropic.Op.sub q11 q41 q13
                                                              let q295 := Tropic.Op.mul q11 q41 q294
                                                              have q296 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q297 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q45
                                                              have q298 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q296 q297
                                                              have q299 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q41 q13) (Tropic.X.NF.atom q11 q41) (Tropic.X.NF.atom q11 q13) q298
                                                              have q300 := Tropic.X.NF.mul _ q41 _ q295 _ _ _ (@Eq.refl (NSA.Obj.El q2) q295) (Tropic.X.NF.atom q11 q41) q299 q293
                                                              have q301 := Tropic.Step.prod_right _ q41 _ q295 rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q41 q13) (@QN_cast _))
                                                              have q302 := Tropic.X.D.good _ _ q34 _ _ _ q300 (Tropic.Step.of_zero _ _ false q301)
                                                              have q303 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q290
                                                              have q304 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q303 (@Eq.refl Bool true)
                                                              have q305 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q53 rfl
                                                              let q306 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q290
                                                              have q307 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q306 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q50)
                                                              have q308 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q304 q305 q307
                                                              have q309 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q13 _ _ _ 1 1 q47
                                                              have q310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q309 rfl
                                                              have q311 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q41 _ _ _ 1 q97
                                                              have q312 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q311 rfl
                                                              let q313 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q13 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                                                              let q314 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q313
                                                              have q315 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q314 q291
                                                              have q316 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q310 q312 q315
                                                              have q317 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q290 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                              have q318 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q314 q51
                                                              have q319 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q306 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q314 q51)
                                                              have q320 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q317 q318 q319
                                                              have q321 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q316 q293 q320
                                                              have q322 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q11 q294 q294)
                                                              have q323 := @Iff.mp _ (Tropic.Good q11 false false q294) (Tropic.Op.eqSub q11 q41 q13) (QN_cast 503500000)
                                                              have q324 := Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left _ _ _ _ q322 q323)
                                                              have q325 := Tropic.X.D.good _ _ q34 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q299 q299 q321) q324
                                                              have q326 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q290 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                              have q327 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q313 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q328 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q327 q63 q182
                                                              have q329 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q326 q328 q182
                                                              have q330 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q50 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              let q331 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q313
                                                              have q332 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q331 q51
                                                              have q333 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q330 q332
                                                              let q334 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q331 q51
                                                              have q335 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q334
                                                              have q336 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q326 q333 q335
                                                              have q337 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q302 q308) (Tropic.X.D.negate _ _ _ _ _ q325 q329) q336
                                                              have q338 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q331
                                                              have q339 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q331 q51 q59 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q331 q56 q338
                                                              have q341 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q309 rfl
                                                              have q342 := Tropic.X.NF.mul _ q13 q13 q34 _ _ _ rfl (Tropic.X.NF.atom q11 q13) (Tropic.X.NF.atom q11 q13) q341
                                                              have q343 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q313 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q351 := fun (q349 : Tropic.Good q11 false false q27) => Tropic.Step.cmp_z _ _ _ _ q15 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q13 q27 (@Eq.refl
                                                                (NSA.Obj.El q2) q27) _ _) q349)
                                                              have q361 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q362 := @Iff.mp _ (Tropic.Good q11 true true q76) (Tropic.Op.leSub q11 q61 q5) (@And.left _ _ (@Cash.NSARules.hyper_floor q5))
                                                              have q363 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q77) _ _ (Classical.byContradiction q29) q362
                                                              have q364 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 true _ _ q126 q363) q185
                                                              have q365 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q239 q183
                                                              have q366 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q183 q239) q184
                                                              have q367 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q365 q366
                                                              have q372 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.minY q11 q36 q92) (Classical.byContradiction q29)
                                                              have q373 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q249
                                                              let q374 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q249
                                                              have q375 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q374 q121
                                                              have q376 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q373 q375
                                                              have q377 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q374 q121)
                                                              have q378 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q376 q225 q377
                                                              have q380 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203
                                                              have q381 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q224 q244 q182
                                                              have q382 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q203 q249 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q183 q239) (@Cash.Proof.z
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q203 q381 q380
                                                              have q383 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q382 q245 q380
                                                              have q390 := Tropic.Mag.ofUnit _ _ q80 _ (@Tropic.Mag.negUnit q11 q78 _ (@Tropic.Mag.ofMul q11 q78 q13 _ (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q13 _
                                                                (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q34 _ (@Tropic.spot_intro q11 q78 9 q34 23 (@Eq.refl (NSA.Obj.El q2) q34) rfl) (@Eq.refl (NSA.Obj.El q2) q34) q72))
                                                              have q397 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q398 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q64
                                                              have q399 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q65 q51 q398 q59 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q397 q63 q182
                                                              have q401 := Tropic.X.D.good _ true q34 false _ _ q194 (Tropic.Op.minY q11 q36 q92)
                                                              have q402 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q403 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q59
                                                              have q404 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q398 q59 q65 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q59 q402 q403
                                                              have q405 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q59 q283
                                                              have q406 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q65 q283 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q398 q59) q59 (@Cash.Proof.node
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q59 q283) q404 q405
                                                              have q407 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q339 q192 q338
                                                              have q408 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q267 q334
                                                              have q426 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q270 q361 q182
                                                              have q428 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q202)
                                                              have q429 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q361 q428
                                                              have q448 := Tropic.X.D.good _ true q74 false _ _ q217 (Tropic.Op.maxY q11 q35 q61)
                                                              have q449 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11))) q65
                                                              have q450 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))) q65) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q107)
                                                              have q451 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q449 q450
                                                              have q454 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q188 rfl
                                                              have q455 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q53 rfl
                                                              let q456 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 1⟩) q64
                                                              let q457 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 1⟩) q50
                                                              have q458 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q457
                                                              have q459 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q454 q455 q458
                                                              have q461 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q265 rfl
                                                              let q462 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩) q191
                                                              have q463 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q457 q462
                                                              have q464 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q455 q461 q463
                                                              have q466 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q50 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                                              have q467 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q59
                                                              have q468 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q457 q457 q59 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q59) q466 q467
                                                              have q469 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q59) q462
                                                              have q470 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q468 q469
                                                              have q471 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q188 rfl
                                                              have q472 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q265 rfl
                                                              let q473 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩) q64
                                                              let q474 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 1⟩) q191
                                                              have q475 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q473 q474
                                                              have q476 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q471 q472 q475
                                                              have q477 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q473 q331
                                                              let q478 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q473 q331
                                                              have q479 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q478 q51
                                                              have q480 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q477 q479
                                                              have q481 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q478 q51) q474
                                                              have q482 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q480 q481
                                                              have q483 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q401 q476) q337 q482
                                                              have q484 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q64 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                              have q485 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q331
                                                              have q486 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q473 q331 q456 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q331 q484 q485
                                                              have q487 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q59 q478 q51 q331 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q331 q486 q56 q338
                                                              have q488 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q191 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                              have q489 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q456 q59) q462 (@Cash.Proof.node (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11) q478 q51) q474 q331 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q331 q487 q488 q338
                                                              have q496 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q397 q192 q182
                                                              let q498 := Tropic.Op.mul q11 (Tropic.Op.sub q11 q227 q14) q267
                                                              have q499 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q265 rfl
                                                              have q500 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q93 _ _ _ 1 q236
                                                              have q501 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q500 (@Eq.refl Bool true)
                                                              let q502 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q93 (nat_lit 1) q119
                                                              let q503 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q502
                                                              have q504 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q283 q503
                                                              have q505 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q499 q501 q504
                                                              have q506 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q498) q233 (@Eq.refl (NSA.Obj.El q2) q267) q505
                                                              have q507 := Tropic.X.clearEq q11 q13 q27 q267 rfl (Tropic.Step.cmp_z _ _ _ _ q15)
                                                              have q508 := Tropic.X.D.good q11 true q74 false q498 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q503 q283) q506 (Tropic.Step.of_zero _ q498 false q507)
                                                              have q509 := Tropic.X.D.good _ _ q74 _ _ _ q162 (Classical.byContradiction q155)
                                                              have q510 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q160 q503
                                                              have q511 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q108 q283
                                                              let q512 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q160 q503
                                                              let q513 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q283 q108
                                                              have q514 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512 q513
                                                              have q515 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q510 q511 q514
                                                              have q516 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q156 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512 q513)
                                                              have q517 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q515 q516
                                                              have q518 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q398 q156
                                                              have q519 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q282 q109
                                                              have q520 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512 q108
                                                              have q521 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512 q513 q267 q108 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512 q108) q519 q520
                                                              have q522 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q156 q398) (@Cash.Proof.node (NSA.Obj.El q2)
                                                                (Tropic.X.NF.setup q11) q512 q108)
                                                              have q523 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q518 q521 q522
                                                              have q525 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q164 q397 q182
                                                              have q526 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512
                                                              have q527 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512
                                                              have q528 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q512 q108 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q107) (@Cash.Proof.z
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q512 q215 q527
                                                              have q529 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q525 q528 q526
                                                              have q530 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q93 _ _ _ 1 q228
                                                              have q531 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q530 (@Eq.refl Bool true)
                                                              have q532 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q502) q104
                                                              have q533 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q531 q99 q532
                                                              have q534 := Tropic.X.NF.mul _ q13 _ q74 _ _ _ (@Eq.refl (NSA.Obj.El q2) q74) (Tropic.X.NF.atom q11 q13) q272 q533
                                                              have q535 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q502 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q536 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q160 q503 q104 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q502) (@Cash.Proof.z
                                                                (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q106 q535 q182
                                                              have q539 := fun (q1 : ¬AlmostEq (Scale.v accuracy) x q8) => have q19 := (fun (q16 : ¬Tropic.Cmp q11 q17 q14 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :);
                                                                have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q24 :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q11 q78 7 q18 23 rfl rfl) (Classical.byContradiction q19) q24 q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q78 q80 _
                                                                (@Tropic.Mag.negUnit q11 q78 _ q89)) _ q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q128) _ q146 :); have q179 := (fun
                                                                (q127 : Tropic.Cmp q11 q70 q18 q77) => have q148 := (Tropic.Mag.weak q11 q78 q80 q70 q18 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q11 q78 7 q18 23 rfl rfl) q77
                                                                (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q11 q78 13 q77 23 rfl rfl) q127 q25 q82 :); have q170 := (fun (q149 : ¬Tropic.Cmp q11 q70 q76 q14) =>
                                                                have q150 := (Tropic.X.D.small _ true _ true q14 _ (Tropic.X.NF.one q11) q149 :); have q167 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                (Tropic.X.D.negate _ _ _ _ _ q150 q151) q163 q166 :); have q168 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q167 q111) (@Iff.mp _ _ (@Tropic.Op.leSub q11 q61 q5)
                                                                (@And.left _ _ (@Cash.NSARules.hyper_floor q5))) :); have q169 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q77) q168 :);
                                                                (Tropic.Step.cmp_link _ _ _ _ q127 q25 q169 :) :); have q173 := (fun (q171 : Tropic.Good q11 false false q76) => have q172 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl
                                                                (NSA.Obj.El q2) q77) q171 :); (Tropic.Step.cmp_link _ _ _ _ q127 q25 q172 :) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q78 12 q76 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) (Classical.byContradiction q170) q173 q82 :); have q175 := (Tropic.Mag.plus q11 q78 q80 (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) q148 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 23 12)))) q174 :); have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q78 q80 _ (@Tropic.Mag.ofMul q11 q78 q27 _
                                                                (Tropic.spot_intro q11 q78 4 q27 23 rfl rfl) q76 _ (@Tropic.spot_intro q11 q78 12 q76 23 rfl rfl) q77 _ (@Tropic.spot_intro q11 q78 13 q77 23 rfl rfl) rfl
                                                                (@Tropic.Step.cmp_link q11 q70 q18 q77 q127 q25))) _ q175 :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q15 q24 _ (Tropic.Mag.plus _ _ _ _ q147 _ q176) (@Tropic.checked q11 q78 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q88 q177) :) :); have q186 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q126 q179) q185 :); have q394 := (fun
                                                                (q73 : ¬Tropic.Good q11 false false q71) => have q223 := (Tropic.X.D.good _ false q18 true _ _ q222 (@Tropic.Step.prod_left q11 _ q27 _ q214
                                                                (@Tropic.Op.maxComp q11 q35 q61 q73)) :); have q254 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q223 q226) q247 q253 :); have q274 := (fun
                                                                (q95 : ¬Tropic.Good q11 false false q94) => have q207 := (Tropic.X.D.good _ false q18 false _ _ q206 (@Tropic.Step.prod_left q11 _ q27 _ rfl
                                                                (@Tropic.Op.minComp q11 q36 q92 q95)) :); have q262 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q186 q207 q213) q254 q261 :); (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q19) q24 (Tropic.X.D.donePos _ _ _ _ q262 q272) :) :); have q276 := (fun (q91 : Tropic.Cmp q11 q70 q34 q94) => Tropic.Step.cmp_link _ _ _ _ q91 q72
                                                                (Classical.byContradiction q274) :); have q281 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q279 q276) q280 :); have q347 := (fun
                                                                (q90 : ¬Tropic.Promo q11 true q34 q7) => have q284 := (Tropic.X.D.negate q11 true q34 q267 q283 (Tropic.X.D.lack q11 q34 true q7 q267 q268 q90) q282 :);
                                                                have q340 := (Tropic.X.D.plus q11 true q34 q59 q334 q331 (Tropic.X.D.plus _ _ _ _ _ _ q281 q284 q286) q337 q339 :);
                                                                have q344 := (Tropic.X.D.doneNeg q11 true q34 q331 q314 q340 q342 q343 :); have q345 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q11 q13 q34 rfl) q344 :);
                                                                (Tropic.Step.prod_nz _ q13 q13 _ (@Eq.refl (NSA.Obj.El q2) q34) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.cmp_z _ _ _ _ q15) q345 :) :);
                                                                have q348 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q347) :); have q352 := (Tropic.Step.prod_nz q11 q7 q27 q8 (Tropic.Op.divRow q11 q7 q13)
                                                                (Tropic.Step.cmp_link _ q70 _ _ q348 q72) q351 :); have q353 := (Tropic.Mag.ofMul q11 q78 q7 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q11 q78 5 q7 23 rfl rfl) q27
                                                                (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q11 q78 4 q27 23 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q11 q78 6 q8 23 rfl rfl)
                                                                (Tropic.Op.divRow q11 q7 q13) q352 :); have q354 := (Tropic.Mag.ofUnit _ _ q80 _ (Tropic.Mag.negUnit _ _ _ q353) :); have q358 := (fun
                                                                (q356 : ¬Tropic.Good q11 true false q7) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q347) (Tropic.Step.sign_cover _ _ q356) :);
                                                                have q359 := (Tropic.Step.prod_sign q11 q7 q27 q8 (Tropic.Op.divRow q11 q7 q13) false false (Classical.byContradiction q358) (Classical.byContradiction q29) :);
                                                                have q369 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left q11 _ q27 _ q214 (@Tropic.Op.maxComp q11 q35 q61 q73)) :); have q370 := (Tropic.X.D.negate _ _ _ _ _
                                                                (Tropic.X.D.good _ _ q8 _ _ _ q222 q369) q226 :); have q371 := (Tropic.X.D.plus _ _ _ _ _ _ q370 (@Tropic.X.D.negate q11 _ q8 _ _ (@Tropic.X.D.good q11 _ q8 _ _ _
                                                                (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q233 rfl q241) (@Tropic.Step.of_zero q11 _ _ q242)) q246) q253 :); have q379 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                (Tropic.X.D.good _ _ q8 false _ _ q206 q372) q371 q378 :); have q386 := (fun (q355 : ¬Tropic.Promo q11 true q8 x) => have q360 := (Tropic.X.D.lack q11 q8 true x q102
                                                                (Tropic.X.NF.atom q11 x) q355 :); have q368 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q360 q361) q364 q367 :); have q384 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                (Tropic.X.D.plus _ _ _ _ _ _ q368 q379 q383) q269 q270 :); (Tropic.Step.prod_nz q11 q7 q27 q8 (Tropic.Op.divRow q11 q7 q13) (Tropic.Step.cmp_link _ q70 _ _ q348 q72) q351
                                                                (Tropic.Step.sign_zero _ _ q359 q384) :) :); have q387 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q386) :); have q388 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                (Tropic.spot_intro q11 q78 14 x 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) m (Tropic.Step.cmp_link _ q70 _ _ q387 q352) q144 :);
                                                                have q389 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q89) _ (Tropic.Mag.plus _ _ _ _ q354 _ q388) :); have q391 := (Tropic.Mag.plus _ _ _ _ q390 _
                                                                (@Tropic.Mag.plus q11 q78 q80 _ (@Tropic.Mag.weak q11 q78 q80 q70 q34 _ (@Tropic.spot_intro q11 q78 9 q34 23 (@Eq.refl (NSA.Obj.El q2) q34) rfl) q7 _
                                                                (Tropic.spot_intro q11 q78 5 q7 23 rfl rfl) q348 q72 q82) _ (@Tropic.Mag.weak q11 q78 q80 q70 q8 _ (Tropic.spot_intro q11 q78 6 q8 23 rfl rfl) x _
                                                                (Tropic.spot_intro q11 q78 14 x 23 rfl rfl) q387 q352 q82)) :); have q392 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q15 q24 _ (Tropic.Mag.plus _ _ _ _ q389 _ q391) (@Tropic.checked q11 q78 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q88 q392) :) :); have q396 := (fun (q69 : Tropic.Cmp q11 q70 q34 q71) => Tropic.Step.cmp_link _ _ _ _ q69 q72 (Classical.byContradiction q394) :);
                                                                have q400 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q68 q396) q399 :); have q413 := (fun (q33 : ¬Tropic.Promo q11 false q34 q7) =>
                                                                have q409 := (Tropic.X.D.plus q11 true q34 q267 q334 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q334 q267)
                                                                (Tropic.X.D.lack q11 q34 false q7 q267 q268 q33) q337 q408 :); have q410 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q400 q401 q406) q409 q407 :);
                                                                have q411 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q11 q13 q34 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q410 q342 q343) :); (Tropic.Step.prod_nz _ q13 q13 _ (@Eq.refl
                                                                (NSA.Obj.El q2) q34) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.cmp_z _ _ _ _ q15) q411 :) :); have q414 := (Tropic.Step.promo_cmp _ _ _ _
                                                                (Classical.byContradiction q413) :); have q416 := (Tropic.Mag.ofUnit _ _ q80 _ (@Tropic.Mag.negUnit q11 q78 _ (@Tropic.Mag.ofMul q11 q78 q7 _
                                                                (Tropic.spot_intro q11 q78 5 q7 23 rfl rfl) q27 _ (Tropic.spot_intro q11 q78 4 q27 23 rfl rfl) q8 _ (Tropic.spot_intro q11 q78 6 q8 23 rfl rfl) (Tropic.Op.divRow q11 q7 q13)
                                                                (@Tropic.Step.prod_nz q11 q7 q27 q8 (Tropic.Op.divRow q11 q7 q13) (Tropic.Step.cmp_link _ q70 _ _ q414 q72) q351))) :); have q417 := (Tropic.Step.prod_nz q11 q7 q27 q8
                                                                (Tropic.Op.divRow q11 q7 q13) (Tropic.Step.cmp_link _ q70 _ _ q414 q72) q351 :); have q424 := (fun (q415 : Tropic.Promo q11 false q8 x) =>
                                                                have q418 := (Tropic.Step.cmp_link _ q70 _ _ (Tropic.Step.promo_cmp _ _ _ _ q415) q417 :); have q419 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                (Tropic.spot_intro q11 q78 14 x 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) m q418 q144 :); have q420 := (Tropic.Mag.plus _ _ _ _
                                                                (Tropic.Mag.ofUnit _ _ q80 _ q89) _ (Tropic.Mag.plus _ _ _ _ q416 _ q419) :); have q421 := (Tropic.Mag.plus _ _ _ _ q390 _ (@Tropic.Mag.plus q11 q78 q80 _
                                                                (@Tropic.Mag.weak q11 q78 q80 q70 q34 _ (@Tropic.spot_intro q11 q78 9 q34 23 (@Eq.refl (NSA.Obj.El q2) q34) rfl) q7 _
                                                                (Tropic.spot_intro q11 q78 5 q7 23 rfl rfl) q414 q72 q82) _ (@Tropic.Mag.weak q11 q78 q80 q70 q8 _ (Tropic.spot_intro q11 q78 6 q8 23 rfl rfl) x _
                                                                (Tropic.spot_intro q11 q78 14 x 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q415) q417 q82)) :); have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q15 q24 _ (Tropic.Mag.plus _ _ _ _ q420 _ q421) (@Tropic.checked q11 q78 _ 23 rfl
                                                                (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q422) :) :); have q425 := (Tropic.X.D.lack q11 q8 false x q102
                                                                (Tropic.X.NF.atom q11 x) q424 :); have q431 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q413) :); have q432 := (Tropic.Step.prod_sign _ q7 _ q8
                                                                (Tropic.Op.divRow q11 q7 q13) true _ (Tropic.Step.sign_cover _ _ q431) (Classical.byContradiction q29) :); have q434 := (fun (q32 : ¬Tropic.Promo q11 true q8 q18) =>
                                                                have q427 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q272 q32) q426 :); have q430 := (Tropic.X.D.donePos _ _ _ _
                                                                (Tropic.X.D.plus _ _ _ _ _ _ q425 q427 q429) q269 :); (Tropic.Step.prod_nz q11 q7 q27 q8 (Tropic.Op.divRow q11 q7 q13) (Tropic.Step.cmp_link _ q70 _ _ q414 q72) q351
                                                                (Tropic.Step.sign_zero _ _ q430 q432) :) :); have q436 := (fun (q31 : ¬Tropic.Good q11 true false q18) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q434)
                                                                (Tropic.Step.sign_cover _ _ q31) :); have q437 := (Tropic.Step.prod_sign _ _ _ q74 rfl _ _ q30 (Classical.byContradiction q436) :); have q439 := (Tropic.Mag.ofUnit _ _ q80 _
                                                                (@Tropic.Mag.negUnit q11 q78 _ (@Tropic.Mag.ofMul q11 q78 q13 _ (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q18 _ (Tropic.spot_intro q11 q78 7 q18 23 rfl rfl) q74 _
                                                                (@Tropic.spot_intro q11 q78 8 q74 23 rfl rfl) rfl (@Tropic.Step.prod_nz q11 q13 q18 q74 rfl (Tropic.Step.cmp_z _ _ _ _ q15) q25))) :);
                                                                have q440 := (Tropic.Mag.weak _ _ _ q70 _ _ (Tropic.spot_intro q11 q78 9 q34 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 5 q7 23 rfl rfl) q414 q72 q82 :); have q446 := (fun
                                                                (q438 : Tropic.Cmp q11 q70 q74 q14) => have q441 := (Tropic.Mag.plus _ _ _ _ q440 _ (@Tropic.Mag.plus q11 q78 q80 _ (@Tropic.Mag.weak q11 q78 q80 q70 q8 _
                                                                (Tropic.spot_intro q11 q78 6 q8 23 rfl rfl) q18 _ (Tropic.spot_intro q11 q78 7 q18 23 rfl rfl) (@Tropic.Step.promo_cmp q11 q8 q18 _
                                                                (Classical.byContradiction q434)) q417 q82) _ (@Tropic.Mag.weak q11 q78 q80 q70 q74 _ (@Tropic.spot_intro q11 q78 8 q74 23 rfl rfl) q14 _
                                                                (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) q438 (@Tropic.Step.prod_nz q11 q13 q18 q74 rfl (Tropic.Step.cmp_z _ _ _ _ q15) q25) q82)) :); have q442 := (Tropic.Mag.plus _ _ _ _
                                                                (Tropic.Mag.plus _ _ _ _ q439 _ q390) _ q441 :); have q443 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q78 q80 _ (@Tropic.Mag.plus q11 q78 q80 _
                                                                (Tropic.Mag.ofUnit _ _ q80 _ q128) _ (Tropic.Mag.ofUnit _ _ q80 _ q89)) _ (@Tropic.Mag.plus q11 q78 q80 _ q416 _ (@Tropic.Mag.strong q11 q78 q80 q12 q14 _
                                                                (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q15 q24))) _ q442 :); have q444 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (Tropic.spot_intro q11 q78 0 q14 23 rfl rfl) _ _ (Tropic.spot_intro q11 q78 3 q13 23 rfl rfl) q15 q24 _ q443 (@Tropic.checked q11 q78 _ 23 rfl (@Eq.refl Bool true)) :);
                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q444) :) :); have q447 := (Tropic.X.D.small _ true _ true q14 _ (Tropic.X.NF.one q11) q446 :);
                                                                have q452 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q447 q151) q448 q451 :); have q460 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                                (Tropic.X.D.small _ true _ true _ _ q68 q396) q459 :); have q493 := (fun (q453 : ¬Tropic.Cmp q11 q70 q34 q94) => have q465 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                                (Tropic.X.D.small _ true _ true _ _ q279 q453) q464 :); have q490 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q460 q465 q470) q483 q489 :);
                                                                have q491 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q11 q13 q34 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q490 q342 q343) :); (Tropic.Step.prod_nz _ q13 q13 _ (@Eq.refl
                                                                (NSA.Obj.El q2) q34) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.cmp_z _ _ _ _ q15) q491 :) :); have q494 := (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q493) q72 :); have q495 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q11 q36 q92 q494) :); have q497 := (Tropic.X.D.negate q11 true q74
                                                                (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q65 q283) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q398 q267)
                                                                (Tropic.X.D.good _ _ q74 _ _ _ q194 q495) q496 :); have q524 := (Tropic.X.D.plus _ _ _ _ _ _ q497 (Tropic.X.D.plus _ _ _ _ _ _ q509 q508 q517) q523 :);
                                                                have q537 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q452 q524 q529) q534 q536 :);
                                                                (Tropic.Step.prod_nz _ q13 q18 _ (@Eq.refl (NSA.Obj.El q2) q74) (Tropic.Step.cmp_z _ _ _ _ q15) q25 (Tropic.Step.sign_zero _ _ q437 q537) :)
                                                              exact Classical.byContradiction q539)

@[simp] theorem bucket_zero : bucket 0 = 0 := by rw [bucket_formula]; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := δz * δz
                                                                       let q3 := -q2
                                                                       let q4 := fixed ℝ
                                                                       let q5 := δ * 0
                                                                       let q6 := hfloor q5
                                                                       let q7 := max q3 q6
                                                                       let q8 := min q2 q7
                                                                       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q11 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                       let q12 := Tropic.Step.one q11
                                                                       have q14 := fun (q9 : Tropic.Good q11 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                                                       let q15 := Q 503500000
                                                                       let q16 := Tropic.Op.mul q11 q15 q15
                                                                       let q17 : (Tropic.Basis q11) := { base := 11, env := Tropic.fork q11 0 (fun h => q12) (Tropic.fork q11 1 (fun h => q15) fun h => q16) }
                                                                       let q18 := Tropic.Step.two q11
                                                                       have q19 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q15 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                       have q20 := Tropic.Mag.strong _ _ q18 _ _ _ (Tropic.spot_intro q11 q17 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 11 rfl rfl) q19 q14
                                                                       have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q12 11 rfl rfl))) _ q20
                                                                       let q23 := Tropic.Step.zero q11
                                                                       have q25 := fun (q22 : Tropic.Good q11 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q11 true true q15) (Tropic.Op.ltNot q11 q23 q15) (@And.left _ _ (@Q_large _))
                                                                         (Tropic.Step.of_zero q11 q15 true q22)
                                                                       have q26 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q17 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 11 rfl rfl) _ _
                                                                         (Tropic.spot_intro q11 q17 2 q16 11 rfl rfl) rfl (Tropic.Step.prod_nz q11 q15 q15 q16 rfl q25 q25)
                                                                       have q27 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q26)
                                                                       have q30 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q31 : (Hy ℝ) := hintCast q3
                                                                       let q32 : (Hy ℝ) := hintCast q2
                                                                       have q33 := Tropic.Op.aliasEq q11 q31 (-q32) (Cash.NSARules.int_neg q2)
                                                                       let q34 : (Hy ℝ) := hintCast δz * hintCast δz
                                                                       have q35 := Tropic.Op.aliasEq q11 q32 q34 (Cash.NSARules.int_mul δz δz)
                                                                       let q36 : (Hy ℝ) := hintCast (hnatCast (QN 503500000))
                                                                       let q37 : (Hy ℝ) := hnatCast (QN 503500000)
                                                                       have q38 := Tropic.Op.aliasEq q11 q36 q37 (Cash.NSARules.int_nat (QN 503500000))
                                                                       have q39 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)))
                                                                       have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 (@Eq.refl Bool true)
                                                                       let q41 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q37 (nat_lit 1) (@Cash.Proof.eps
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)))
                                                                       have q42 := Tropic.X.NF.scale q11 q37 q36 q41 q41 0 1 0 0 (@Eq.refl Bool true) q38 (Tropic.X.NF.atom q11 q37) q40
                                                                       have q43 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q44 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 1 q43
                                                                       have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                                       let q46 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q37 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q47 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q46
                                                                       have q48 := Tropic.X.NF.mul q11 q36 q36 q34 q41 q41 q47 (@Eq.refl (NSA.Obj.El q4) q34) q42 q42 q45
                                                                       have q49 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q46
                                                                       have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
                                                                       have q51 := Tropic.X.NF.scale q11 q34 q32 q47 q47 0 1 0 0 (@Eq.refl Bool true) q35 q48 q50
                                                                       have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q53 := Tropic.X.NF.sub _ q23 _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) _ _ (Tropic.Op.negRow q11 q32) (@Eq.refl (NSA.Obj.El q4) q23) q51 q52
                                                                       have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                                                                       let q55 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q46
                                                                       have q56 := Tropic.X.NF.scale q11 (-q32) q31 q55 q55 0 1 0 0 (@Eq.refl Bool true) q33 q53 q54
                                                                       let q57 : (Hy ℝ) := hintCast q6
                                                                       let q58 := max q31 q57
                                                                       have q59 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q60 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q58 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q61 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q60
                                                                       have q62 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q61
                                                                       have q63 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q59 q62
                                                                       have q64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q58 q31) (Tropic.X.NF.atom q11 q58) q56 q63
                                                                       let q66 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q67 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q68 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q67 q62
                                                                       have q69 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q58 q57) (Tropic.X.NF.atom q11 q58) (Tropic.X.NF.atom q11 q57) q68
                                                                       have q71 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q72 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q73 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q66
                                                                       let q74 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q60
                                                                       let q75 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q66
                                                                       have q76 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q61 q73 q74 q75 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q71 q67 q72
                                                                       let q78 : (Hy ℝ) := hintCast q7
                                                                       let q79 := min q32 q78
                                                                       have q80 := Tropic.Op.aliasEq q11 q78 q58 (Cash.NSARules.int_max q3 q6)
                                                                       have q81 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q60
                                                                       have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
                                                                       have q83 := Tropic.X.NF.scale q11 q58 q78 q61 q61 0 1 0 0 (@Eq.refl Bool true) q80 (Tropic.X.NF.atom q11 q58) q82
                                                                       let q84 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q79 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q85 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q85 q62
                                                                       have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q78 q79) q83 (Tropic.X.NF.atom q11 q79) q86
                                                                       have q88 := Tropic.X.D.good _ true q12 false _ _ q87 (Tropic.Op.minY q11 q32 q78)
                                                                       have q89 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q90 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75
                                                                       have q91 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q74 q75 q61 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q75 q89 q90
                                                                       have q92 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q84)
                                                                       have q93 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q91 q92
                                                                       have q94 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q11 q15 q23 q5 rfl) (Tropic.Op.zeroRow q11)
                                                                       have q95 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75
                                                                       have q96 := Tropic.X.NF.sub q11 q57 q5 (Tropic.Op.sub q11 q57 q5) q75 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q75 (Tropic.Op.subRow q11 q57 q5)
                                                                         (Tropic.X.NF.atom q11 q57) (Tropic.X.NF.scaleZero q11 q15 q5 0 q94) q95
                                                                       have q97 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q57 q5)) (Tropic.Op.leSub q11 q57 q5) (@And.left _ _ (@Cash.NSARules.hyper_floor q5))
                                                                       have q98 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q99 := Tropic.X.D.negate q11 true q12 q75 q73 (Tropic.X.D.good _ _ q12 _ _ _ q96 q97) q98
                                                                       have q100 := Tropic.Op.aliasEq q11 (hintCast 0) q23 Cash.NSARules.int_zero
                                                                       let q101 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q102 := @Cash.Proof.mzr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q101
                                                                       have q103 := Tropic.X.NF.scale q11 q23 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11)) 0 1 0 0 rfl q100 rfl q102
                                                                       let q104 : (Hy ℝ) := hintCast q8
                                                                       have q105 := Tropic.Op.aliasEq q11 q104 q79 (Cash.NSARules.int_min q2 q7)
                                                                       have q106 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q84
                                                                       have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 (@Eq.refl Bool true)
                                                                       let q108 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q84
                                                                       have q109 := Tropic.X.NF.scale q11 q79 q104 q108 q108 0 1 0 0 (@Eq.refl Bool true) q105 (Tropic.X.NF.atom q11 q79) q107
                                                                       have q110 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q108
                                                                       have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q104 (hintCast 0)) q109 q103 q110
                                                                       have q112 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q113 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q108
                                                                       let q114 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q115 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q108 q101 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q108 q112 q113
                                                                       let q116 := Tropic.Op.sub q11 q104 (hintCast 0)
                                                                       have q117 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q116 q12) q111 (Tropic.X.NF.one q11) q115
                                                                       let q119 := Tropic.Op.sub q11 q116 q12
                                                                       have q120 := Tropic.X.Map.gap q11 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q8 0 rfl
                                                                       let q123 := Tropic.Op.sub q11 q32 q79
                                                                       let q126 := q57 + 1
                                                                       let q127 := Tropic.Op.sub q11 q126 q5
                                                                       have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q71 q85 q72
                                                                       have q131 := Tropic.X.Map.eq q11 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q8 0
                                                                       have q134 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q73 q114
                                                                       have q135 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q73) q108
                                                                       have q136 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q134 q135
                                                                       have q138 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114
                                                                       have q139 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q98 q138
                                                                       have q140 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q84) (@Cash.Proof.node
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q73) q108 q114 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q114 q139 q85 q138
                                                                       have q149 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q108 q101
                                                                       have q150 := @Eq.refl (NSA.Obj.El q4) (Tropic.Op.add q11 q116 q12)
                                                                       have q151 := Tropic.X.NF.add _ _ _ _ _ _ _ q150 q111 (Tropic.X.NF.one q11) q149
                                                                       have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q154 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q101 q108 q114 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q84)
                                                                         (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11)) q30 q153 q72
                                                                       have q155 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q74 q114
                                                                       have q156 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q74)
                                                                       have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q155 q153 q156
                                                                       have q159 := Tropic.X.D.good _ true q127 false _ _ q69 (Tropic.Op.maxY q11 q31 q57)
                                                                       have q160 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q71 q138
                                                                       have q161 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q73
                                                                       have q162 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q61 q73 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q74) q114 (@Cash.Proof.node
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q73) q160 q161
                                                                       have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q112 q67 q72
                                                                       have q164 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75 q101
                                                                       have q165 := Tropic.X.NF.add _ q57 q12 q126 _ _ _ (@Eq.refl (NSA.Obj.El q4) q126) (Tropic.X.NF.atom q11 q57) (Tropic.X.NF.one q11) q164
                                                                       have q166 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q101 q75)
                                                                       have q167 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) _ (Tropic.Op.subRow q11 q126 q5) q165
                                                                         (Tropic.X.NF.scaleZero q11 q15 q5 0 q94) q166
                                                                       have q174 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47
                                                                       have q175 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q85 q174
                                                                       have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q32 q79) q51 (Tropic.X.NF.atom q11 q79) q175
                                                                       have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q59 q85 q72
                                                                       have q180 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q55
                                                                       have q181 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q153 q180
                                                                       let q182 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q183 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q182
                                                                       have q184 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q183
                                                                       have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q184 rfl
                                                                       let q186 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q37 (nat_lit 1) q182
                                                                       let q187 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q186
                                                                       have q188 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47 q187
                                                                       have q189 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q45 q185 q188
                                                                       let q190 := Tropic.Op.sub q11 q37 q15
                                                                       let q191 := Tropic.Op.mul q11 q37 q190
                                                                       have q192 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q193 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q41
                                                                       have q194 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q192 q193
                                                                       have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q37 q15) (Tropic.X.NF.atom q11 q37) (Tropic.X.NF.atom q11 q15) q194
                                                                       have q196 := Tropic.X.NF.mul _ q37 _ q191 _ _ _ (@Eq.refl (NSA.Obj.El q4) q191) (Tropic.X.NF.atom q11 q37) q195 q189
                                                                       have q197 := Tropic.Step.prod_right _ q37 _ q191 rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q37 q15) (@QN_cast _))
                                                                       have q198 := Tropic.X.D.good _ _ q16 _ _ _ q196 (Tropic.Step.of_zero _ _ false q197)
                                                                       have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q49 rfl
                                                                       have q200 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q186
                                                                       have q201 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q200 (@Eq.refl Bool true)
                                                                       let q202 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q186
                                                                       have q203 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q46) q202
                                                                       have q204 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q199 q201 q203
                                                                       have q205 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q15 _ _ _ 1 1 q43
                                                                       have q206 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q205 rfl
                                                                       have q207 := @Cash.Proof.epsR (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q182
                                                                       have q208 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q37 _ _ _ 1 q207
                                                                       have q209 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q208 rfl
                                                                       let q210 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q211 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q210
                                                                       have q212 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q187 q211
                                                                       have q213 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q209 q206 q212
                                                                       have q214 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47 q211
                                                                       have q215 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q186 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                       have q216 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47 q211) q202
                                                                       have q217 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q214 q215 q216
                                                                       have q218 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q189 q213 q217
                                                                       have q219 := @Eq.refl (NSA.Obj.El q4) (Tropic.Op.mul q11 q190 q190)
                                                                       have q220 := @Iff.mp _ (Tropic.Good q11 false false q190) (Tropic.Op.eqSub q11 q37 q15) (QN_cast 503500000)
                                                                       have q221 := Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left _ _ _ _ q219 q220)
                                                                       have q222 := Tropic.X.D.good _ _ q16 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q195 q195 q218) q221
                                                                       have q223 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q186 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q224 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q59 q224 q72
                                                                       have q226 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q225 q223 q72
                                                                       have q227 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q46 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q228 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q210
                                                                       have q229 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47 q228
                                                                       have q230 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q227 q229
                                                                       let q231 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47 q228
                                                                       have q232 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q231
                                                                       have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q230 q223 q232
                                                                       have q234 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q198 q204) (Tropic.X.D.negate _ _ _ _ _ q222 q226) q233
                                                                       have q235 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q228
                                                                       have q236 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q47 q228 q55 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q228 q52 q235
                                                                       have q238 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
                                                                       have q240 := Tropic.X.NF.mul _ q15 q15 q16 _ _ _ rfl (Tropic.X.NF.atom q11 q15) (Tropic.X.NF.atom q11 q15) q239
                                                                       have q252 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q71 q59 q72
                                                                       have q254 := Tropic.X.D.good _ true q16 false _ _ q69 (Tropic.Op.maxY q11 q31 q57)
                                                                       have q255 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q55 q73
                                                                       let q256 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q73 q55
                                                                       have q257 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q256
                                                                       have q258 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q89 q255 q257
                                                                       have q259 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q256
                                                                       have q263 := fun (q261 : ¬Tropic.Good q11 true false q127) => Iff.mp (Tropic.Op.ltNot q11 q5 q126) (@And.right _ _ (@Cash.NSARules.hyper_floor q5)) (@Iff.mpr _ _
                                                                         (@Tropic.Op.leSub q11 q126 q5) (@Tropic.Step.sign_cover q11 q127 q261))
                                                                       have q264 := Tropic.X.D.good _ _ q16 _ _ _ q167 (Classical.byContradiction q263)
                                                                       have q265 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75 q231
                                                                       have q266 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q101 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75 q231)
                                                                       have q267 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q265 q266
                                                                       have q268 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q67 q236 q235
                                                                       have q269 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q114 q256 q101 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q75 q231) (@Cash.Proof.z
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q228 q228 q112 q268 q235
                                                                       have q276 := Tropic.checked q11 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 2))))))) 11 rfl rfl
                                                                       have q278 := fun (q1 : ¬q8 = 0) => have q250 := (fun (q65 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q58 q31)) => have q70 := (Tropic.Step.of_zero _ _ true
                                                                         (Tropic.Op.maxComp q11 q31 q57 q65) :); have q77 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q69 q70) q76 :); have q143 := (fun
                                                                         (q133 : ¬Tropic.Promo q11 false q12 q119) => have q137 := (Tropic.X.D.plus _ _ _ _ _ _ q99 (Tropic.X.D.lack _ _ _ _ _ q117 q133) q136 :);
                                                                         have q141 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q77 q88 q93) q137 q140 :); have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ q141
                                                                         (Tropic.X.NF.one q11) q112 :); (Tropic.Step.pos_one _ q142 :) :); have q145 := (fun (q132 : ¬Tropic.Good q11 true true q116) => Tropic.Step.promo_sign _ _ _ _
                                                                         (Classical.byContradiction q143) (Tropic.X.Gap.pos _ _ q120 q132) :); have q148 := (fun (q130 : Tropic.Good q11 true false q116) =>
                                                                         have q146 := (Tropic.Step.sign_zero _ _ q130 (Classical.byContradiction q145) :); have q147 := (@Iff.mpr _ (Tropic.Good q11 false false q116) q131 q146 :);
                                                                         (q1 q147 :) :); have q152 := (Tropic.X.D.good _ true q127 true _ _ q151 (Tropic.X.Gap.neg _ _ q120 q148) :); have q171 := (fun
                                                                         (q124 : ¬Tropic.Good q11 false false q123) => have q125 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q11 q32 q78 q124) :);
                                                                         have q129 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q127 _ _ _ q87 q125) q128 :); have q158 := (Tropic.X.D.plus _ _ _ _ _ _ q129
                                                                         (Tropic.X.D.negate _ _ _ _ _ q152 q154) q157 :); have q168 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q159 q158 q162) q167 q163 :);
                                                                         have q169 := (@Iff.mpr _ (Tropic.Good q11 true true q127) (@Tropic.Op.leSub q11 _ q5) q168 :); (Iff.mp (@Tropic.Op.ltNot q11 q5 _) (@And.right _ _
                                                                         (@Cash.NSARules.hyper_floor q5)) q169 :) :); have q173 := (fun (q122 : Tropic.Cmp q11 q18 q16 q123) => Tropic.Step.cmp_link _ _ _ _ q122
                                                                         (Tropic.Step.prod_nz q11 q15 q15 q16 rfl q25 q25) (Classical.byContradiction q171) :); have q178 := (Tropic.X.D.negate _ _ _ _ _
                                                                         (Tropic.X.D.small _ true _ true _ _ q176 q173) q177 :); have q243 := (fun (q121 : ¬Tropic.Promo q11 true q16 q116) => have q179 := (Tropic.X.D.negate _ _ _ _ _
                                                                         (Tropic.X.D.lack _ _ _ _ _ q111 q121) q153 :); have q237 := (Tropic.X.D.plus q11 true q16 q55 q231 q228 (Tropic.X.D.plus _ _ _ _ _ _ q178 q179 q181) q234 q236 :);
                                                                         have q241 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q11 q15 q16 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q237 q240 q238) :); (Tropic.Step.prod_nz q11 q15 q15 q16
                                                                         (@Eq.refl (NSA.Obj.El q4) q16) q25 q25 q241 :) :); have q244 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q243) :); have q246 := (fun
                                                                         (q118 : Tropic.Promo q11 false q12 q119) => Tropic.Step.promo_sign _ _ _ _ q118 (Tropic.X.Gap.pos _ _ q120 q244) :); have q247 := (Tropic.X.D.plus _ _ _ _ _ _ q99
                                                                         (Tropic.X.D.lack _ _ _ _ _ q117 q246) q136 :); have q248 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q77 q88 q93) q247 q140 :);
                                                                         have q249 := (Tropic.X.D.doneNeg _ _ _ _ _ q248 (Tropic.X.NF.one q11) q112 :); (Tropic.Step.pos_one _ q249 :) :); have q251 := (Tropic.Step.of_zero _ _ true
                                                                         (Classical.byContradiction q250) :); have q253 := (Tropic.X.D.negate q11 true q16 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q61 q47) (@Cash.Proof.node
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q74 q55) (Tropic.X.D.good _ _ q16 _ _ _ q64 q251) q252 :); have q273 := (fun (q28 : ¬Tropic.Cmp q11 q18 q16 q12) =>
                                                                         have q29 := (Tropic.X.D.small _ true _ true q12 _ (Tropic.X.NF.one q11) q28 :); have q260 := (Tropic.X.D.plus q11 true q16 q114 q256 (@Cash.Proof.node (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11) q114 q256) (Tropic.X.D.negate _ _ _ _ _ q29 q30) (Tropic.X.D.plus _ _ _ _ _ _ q253 q254 q258) q259 :);
                                                                         have q270 := (Tropic.X.D.plus _ _ _ _ _ _ q260 (Tropic.X.D.plus _ _ _ _ _ _ q264 q234 q267) q269 :); have q271 := (Tropic.Step.sign_zero _ _
                                                                         (Tropic.Step.square q11 q15 q16 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q270 q240 q238) :); (Tropic.Step.prod_nz q11 q15 q15 q16 (@Eq.refl
                                                                         (NSA.Obj.El q4) q16) q25 q25 q271 :) :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q17 2 q16 11 rfl rfl) _ _
                                                                         (Tropic.spot_intro q11 q17 0 q12 11 rfl rfl) (Classical.byContradiction q273) (Tropic.Step.prod_nz q11 q15 q15 q16 rfl q25 q25) (Tropic.Mag.rootMark q11 q18) :);
                                                                         have q275 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q27 _ q274) :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q11 q17 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 11 rfl rfl) q19 q14 _ q275 q276 :); (Tropic.Mag.finish _ _ q277 :)
                                                                       exact Classical.byContradiction q278)
@[simp] theorem bucket_one : bucket 1 = δz := by rw [bucket_formula]; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := δz * δz
                                                                       let q3 := -q2
                                                                       let q4 := fixed ℝ
                                                                       let q5 := δ * 1
                                                                       let q6 := hfloor q5
                                                                       let q7 := max q3 q6
                                                                       let q8 := min q2 q7
                                                                       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q11 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                       let q12 := Tropic.Step.one q11
                                                                       have q14 := fun (q9 : Tropic.Good q11 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                                                       let q16 := QN 503500000
                                                                       let q17 : (Hy ℝ) := hintCast (hnatCast q16)
                                                                       let q19 := Tropic.Step.two q11
                                                                       let q20 := Q 503500000
                                                                       let q21 : (Hy ℝ) := hnatCast q16
                                                                       let q22 := Tropic.Step.zero q11
                                                                       let q23 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q25 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q26 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q25
                                                                       have q27 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q26
                                                                       have q28 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q24 q27
                                                                       have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q21 q20) (Tropic.X.NF.atom q11 q21) (Tropic.X.NF.atom q11 q20) q28
                                                                       have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q21 q20) (@QN_cast _))
                                                                       have q32 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q33 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q25
                                                                       have q34 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q35 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q23)
                                                                       have q36 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q34 q35
                                                                       have q40 := fun (q18 : ¬Tropic.Cmp q11 q19 q20 q21) => have q31 := (Tropic.X.D.small q11 true q20 true q21 q26 (Tropic.X.NF.atom q11 q21) q18 :);
                                                                         have q37 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q11 true q20 q26 q33 q31 q32) (Tropic.X.D.good _ _ q20 _ _ _ q29 q30) q36 :);
                                                                         have q38 := (Tropic.X.D.doneNeg _ _ _ _ _ q37 (Tropic.X.NF.atom q11 q20) q24 :);
                                                                         (@Iff.mp (0 < q20) (¬Tropic.Good q11 true true q20) (Tropic.Op.ltNot q11 q22 q20) (@And.left _ _ (@Q_large _)) q38 :)
                                                                       have q43 := fun (q41 : Tropic.Good q11 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q11 true true q20) (Tropic.Op.ltNot q11 q22 q20) (@And.left _ _ (@Q_large _))
                                                                         (Tropic.Step.of_zero q11 q20 true q41)
                                                                       have q44 := Tropic.Op.aliasEq q11 q17 q21 (Cash.NSARules.int_nat q16)
                                                                       have q45 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q25
                                                                       have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
                                                                       have q47 := Tropic.X.NF.scale q11 q21 q17 q26 q26 0 1 0 0 (@Eq.refl Bool true) q44 (Tropic.X.NF.atom q11 q21) q46
                                                                       have q52 := fun (q15 : Tropic.Good q11 false false q17) => have q48 := (Tropic.X.D.good q11 true q21 true q17 q26 q47 (Tropic.Step.of_zero q11 q17 true q15) :);
                                                                         have q49 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q48 q32) (Tropic.X.NF.atom q11 q21) q34 :); have q50 := (Tropic.Step.sign_zero q11 q21
                                                                         (Cash.NSARules.nat_nonneg q16) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 q50 :)
                                                                       let q53 : (Hy ℝ) := hintCast δz * hintCast δz
                                                                       let q54 : (Tropic.Basis q11) := { base := 19, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q12) fun h => q20) (Tropic.fork q11 2 (fun h => q17)
                                                                         (Tropic.fork q11 3 (fun h => q53) fun h => q21)) }
                                                                       have q55 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q54 2 q17 19 rfl rfl) _ _ (Tropic.spot_intro q11 q54 2 q17 19 rfl rfl) _ _
                                                                         (Tropic.spot_intro q11 q54 3 q53 19 rfl rfl) (@Eq.refl (NSA.Obj.El q4) q53) (Tropic.Step.prod_nz q11 q17 q17 q53 rfl q52 q52)
                                                                       have q56 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q55)
                                                                       have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q12 19 rfl rfl))) _ q56
                                                                       have q62 := fun (q58 : ¬Tropic.Cmp q11 q19 q21 q17) => have q59 := (Tropic.X.D.small q11 false q21 false q17 q26 q47 q58 :); have q60 := (Tropic.X.D.donePos _ _ _ _ q59
                                                                         (Tropic.X.NF.atom q11 q21) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 q60 :)
                                                                       have q63 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43
                                                                       have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q54 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q11 q54 2 q17 19 rfl rfl) (Classical.byContradiction q62) q63
                                                                         (Tropic.Mag.rootMark q11 q19)
                                                                       let q66 : (Hy ℝ) := hintCast q2
                                                                       have q67 := Tropic.Op.aliasEq q11 q66 q53 (Cash.NSARules.int_mul δz δz)
                                                                       have q68 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q69 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) q21 _ _ _ 1 1 q68
                                                                       have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                       let q71 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q21 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q72 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q71
                                                                       have q73 := Tropic.X.NF.mul q11 q17 q17 q53 q26 q26 q72 (@Eq.refl (NSA.Obj.El q4) q53) q47 q47 q70
                                                                       have q74 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q71
                                                                       have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
                                                                       have q76 := Tropic.X.NF.scale q11 q53 q66 q72 q72 0 1 0 0 (@Eq.refl Bool true) q67 q73 q75
                                                                       let q77 : (Hy ℝ) := hintCast q7
                                                                       let q78 := min q66 q77
                                                                       have q79 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q72
                                                                       let q80 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q78 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q81 q79
                                                                       have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q66 q78) q76 (Tropic.X.NF.atom q11 q78) q82
                                                                       let q85 : (Hy ℝ) := hintCast q3
                                                                       let q86 : (Hy ℝ) := hintCast q6
                                                                       let q87 := max q85 q86
                                                                       let q88 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q86 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q89 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q90 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q87 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q91 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q90
                                                                       have q92 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q91
                                                                       have q93 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q89 q92
                                                                       have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q87 q86) (Tropic.X.NF.atom q11 q87) (Tropic.X.NF.atom q11 q86) q93
                                                                       let q95 := q86 + 1
                                                                       let q96 := Tropic.Op.sub q11 q95 q5
                                                                       have q97 := Tropic.X.D.good _ true q96 false _ _ q94 (Tropic.Op.maxY q11 q85 q86)
                                                                       have q98 := Tropic.Op.aliasEq q11 q77 q87 (Cash.NSARules.int_max q3 q6)
                                                                       have q99 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q90
                                                                       have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
                                                                       have q101 := Tropic.X.NF.scale q11 q87 q77 q91 q91 0 1 0 0 (@Eq.refl Bool true) q98 (Tropic.X.NF.atom q11 q87) q100
                                                                       have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q81 q92
                                                                       have q103 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q77 q78) q101 (Tropic.X.NF.atom q11 q78) q102
                                                                       have q105 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q106 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       let q107 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q80
                                                                       let q108 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q90
                                                                       let q109 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q80
                                                                       have q110 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q91 q107 q108 q109 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q105 q81 q106
                                                                       let q112 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q88
                                                                       have q113 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q112
                                                                       have q114 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q105 q113
                                                                       have q115 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q112 q109
                                                                       have q116 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q114 q115
                                                                       have q117 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q21 q20) (@QN_cast _))
                                                                       have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q32 q24 q106
                                                                       have q119 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q96 _ _ _ q29 q117) q118
                                                                       have q120 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q109
                                                                       have q121 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33 q109 q26 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q109 q34 q120
                                                                       let q122 : (Hy ℝ) := hintCast q8
                                                                       have q123 := Tropic.Op.aliasEq q11 q122 q78 (Cash.NSARules.int_min q2 q7)
                                                                       have q124 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q80
                                                                       have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
                                                                       have q126 := Tropic.X.NF.scale q11 q78 q122 q109 q109 0 1 0 0 (@Eq.refl Bool true) q123 (Tropic.X.NF.atom q11 q78) q125
                                                                       have q127 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q122 q17) q126 q47 q121
                                                                       let q128 := Tropic.Op.sub q11 q122 q17
                                                                       have q129 := @Eq.refl (NSA.Obj.El q4) (Tropic.Op.add q11 q128 q12)
                                                                       let q130 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33 q109
                                                                       let q131 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q132 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q130 q131
                                                                       have q133 := Tropic.X.NF.add _ _ _ _ _ _ _ q129 q127 (Tropic.X.NF.one q11) q132
                                                                       have q134 := Tropic.X.Map.gap q11 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q8 δz rfl
                                                                       have q136 := Tropic.X.Map.eq q11 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q8 δz
                                                                       have q141 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q54 0 q12 19 rfl rfl)
                                                                       have q142 := @Iff.mp _ (¬Tropic.Cmp q11 q19 q20 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                       have q143 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q11 q54 0 q12 19 rfl rfl) _ _ (Tropic.spot_intro q11 q54 1 q20 19 rfl rfl) q142 q14
                                                                       have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q141) _ (Tropic.Mag.plus _ _ _ _ q56 _ q143)
                                                                       have q146 := Tropic.checked q11 q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 19 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))))) 19 rfl rfl
                                                                       have q148 := fun (q140 : Tropic.Cmp q11 q19 q53 q12) => have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q64 2) _ (@Tropic.Mag.plus q11 q54 q19 _
                                                                         (@Tropic.Mag.times q11 q54 q19 _ (@Tropic.Mag.weak q11 q54 q19 q19 q20 _ (Tropic.spot_intro q11 q54 1 q20 19 rfl rfl) q21 _
                                                                         (Tropic.spot_intro q11 q54 4 q21 19 rfl rfl) (Classical.byContradiction q40) q43 (Tropic.Mag.rootMark q11 q19)) 2) _ (@Tropic.Mag.weak q11 q54 q19 q19 q53 _
                                                                         (Tropic.spot_intro q11 q54 3 q53 19 rfl rfl) q12 _ (Tropic.spot_intro q11 q54 0 q12 19 rfl rfl) q140 (Tropic.Step.prod_nz q11 q17 q17 q53 rfl q52 q52)
                                                                         (Tropic.Mag.rootMark q11 q19))) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q54 0 q12 19 rfl rfl) _ _
                                                                         (Tropic.spot_intro q11 q54 1 q20 19 rfl rfl) q142 q14 _ (Tropic.Mag.plus _ _ _ _ q144 _ q145) q146 :); (Tropic.Mag.finish _ _ q147 :)
                                                                       have q149 := Tropic.X.D.small _ true _ true q12 _ (Tropic.X.NF.one q11) q148
                                                                       have q150 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q151 := Tropic.Op.aliasEq q11 q85 (-q66) (Cash.NSARules.int_neg q2)
                                                                       have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 rfl
                                                                       have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q154 := Tropic.X.NF.sub _ q22 _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) _ _ (Tropic.Op.negRow q11 q66) (@Eq.refl (NSA.Obj.El q4) q22) q76 q153
                                                                       let q155 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q71
                                                                       have q156 := Tropic.X.NF.scale q11 (-q66) q85 q155 q155 0 1 0 0 (@Eq.refl Bool true) q151 q154 q152
                                                                       have q157 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q158 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q91 q72 q155 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q91 q157 q92
                                                                       have q159 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q87 q85) (Tropic.X.NF.atom q11 q87) q156 q158
                                                                       have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q105 q157 q106
                                                                       let q162 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11))
                                                                       have q163 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q108
                                                                       have q164 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q108) q155
                                                                       have q165 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q163 q164
                                                                       have q169 := fun (q167 : ¬Tropic.Good q11 true false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q11 true true q20) (Tropic.Op.ltNot q11 q22 q20) (@And.left _ _
                                                                         (@Q_large _)) (Tropic.Step.sign_cover _ _ q167)
                                                                       let q170 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q23
                                                                       have q171 := Tropic.X.D.good q11 true q53 false q20 q170 (Tropic.X.NF.atom q11 q20) (Classical.byContradiction q169)
                                                                       have q172 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q11 q20 q12 q5 rfl) (Tropic.Op.oneRow q11)
                                                                       have q173 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q23
                                                                       have q174 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
                                                                       have q175 := Tropic.X.NF.scale q11 q20 q5 q170 q170 0 1 0 0 rfl q172 (Tropic.X.NF.atom q11 q20) q174
                                                                       let q176 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q88
                                                                       have q177 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 q131
                                                                       have q178 := Tropic.X.NF.add _ q86 q12 q95 _ _ _ (@Eq.refl (NSA.Obj.El q4) q95) (Tropic.X.NF.atom q11 q86) (Tropic.X.NF.one q11) q177
                                                                       have q179 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q131 q176)
                                                                       have q180 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q24 q179
                                                                       have q181 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q95 q5) q178 q175 q180
                                                                       have q184 := fun (q182 : ¬Tropic.Good q11 true false q96) => Iff.mp (Tropic.Op.ltNot q11 q5 q95) (@And.right _ _ (@Cash.NSARules.hyper_floor q5)) (@Iff.mpr _ _
                                                                         (@Tropic.Op.leSub q11 q95 q5) (@Tropic.Step.sign_cover q11 q96 q182))
                                                                       have q185 := Tropic.X.D.good _ _ q53 _ _ _ q181 (Classical.byContradiction q184)
                                                                       have q186 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q187 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q186 q179
                                                                       have q188 := Tropic.X.D.good _ true q53 false _ _ q94 (Tropic.Op.maxY q11 q85 q86)
                                                                       have q189 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q91 q131
                                                                       have q190 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q131 q91)
                                                                       have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q189 q89 q190
                                                                       have q192 := Tropic.X.D.plus _ _ _ _ _ _ q188 (Tropic.X.D.plus _ _ _ _ _ _ q171 q185 q187) q191
                                                                       have q193 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q194 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q195 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q108 q131 q91 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q193 q194 q106
                                                                       have q196 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155
                                                                       have q197 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q108) q155 (@Cash.Proof.node
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q131 q91) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q155 q195 q196
                                                                       have q201 := fun (q139 : ¬Tropic.Cmp q11 q19 q53 (Tropic.Op.sub q11 q87 q85)) => have q161 := (Tropic.X.D.negate q11 true q53 (@Cash.Proof.node (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11) q91 q72) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q108 q155) (Tropic.X.D.small _ true _ true _ _ q159 q139) q160 :);
                                                                         have q166 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q149 q150) q161 q165 :); have q198 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                         (Tropic.X.D.plus _ _ _ _ _ _ q166 q192 q197) q73 q153 :); have q199 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q11 q17 q53 rfl) q198 :);
                                                                         (Tropic.Step.prod_nz q11 q17 q17 q53 rfl q52 q52 q199 :)
                                                                       have q202 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.prod_nz q11 q17 q17 q53 rfl q52 q52)
                                                                       have q203 := Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q11 q85 q86 q202)
                                                                       have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q105 q89 q106
                                                                       have q205 := Tropic.X.D.negate q11 true q12 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q91 q112) (@Cash.Proof.node (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11) q108 q176) (Tropic.X.D.good _ _ q12 _ _ _ q94 q203) q204
                                                                       have q206 := Tropic.X.D.good _ true q12 false _ _ q103 (Tropic.Op.minY q11 q66 q77)
                                                                       have q207 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176
                                                                       have q208 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q108 q176 q91 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q176 q194 q207
                                                                       have q209 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 q107
                                                                       have q210 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q91 q107 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q108 q176) q176
                                                                         (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 q107) q208 q209
                                                                       have q211 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176
                                                                       have q212 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q23) q170
                                                                         (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q176 q24 q211
                                                                       have q213 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q86 q5) (Tropic.X.NF.atom q11 q86) q175 q212
                                                                       have q214 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q86 q5)) (Tropic.Op.leSub q11 q86 q5) (@And.left _ _ (@Cash.NSARules.hyper_floor q5))
                                                                       have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q216 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q23) q112 q170
                                                                         (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11)) q215 q24 q106
                                                                       have q217 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q213 q214) q216
                                                                       have q218 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q130
                                                                       have q219 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q130 q131 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q130 q193 q218
                                                                       have q220 := Tropic.X.NF.sub q11 q128 q12 (Tropic.Op.sub q11 q128 q12) q130 q131 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q130)
                                                                         (Tropic.Op.subRow q11 q128 q12) q127 (Tropic.X.NF.one q11) q219
                                                                       have q221 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q112 q162
                                                                       have q222 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q170 q109
                                                                       let q223 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q109 q170
                                                                       have q224 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33 q223
                                                                       have q225 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q222 q224
                                                                       let q226 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q112
                                                                       have q227 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q226 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33 q223)
                                                                       have q228 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q221 q225 q227
                                                                       have q230 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q226 q109
                                                                       have q231 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q109
                                                                       have q232 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q109 q170 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q23)
                                                                         (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q109 q24 q231
                                                                       have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q32 q232 q120
                                                                       have q234 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q233 q230
                                                                       have q236 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162
                                                                       have q237 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q215 q236
                                                                       have q238 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 q107 q226 q109 q162 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q162 q237 q81 q236
                                                                       have q241 := fun (q138 : ¬Tropic.Promo q11 false q12 (Tropic.Op.sub q11 q128 q12)) => have q229 := (Tropic.X.D.plus _ _ _ _ _ _ q217
                                                                         (Tropic.X.D.lack _ _ _ _ _ q220 q138) q228 :); have q235 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.good q11 _ q12 _ _ _ q29 q30) q229 q234 :);
                                                                         have q239 := (Tropic.X.D.plus q11 true q12 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q176 q107) (@Cash.Proof.node (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11) q226 q109) q162 (Tropic.X.D.plus _ _ _ _ _ _ q205 q206 q210) q235 q238 :); have q240 := (Tropic.X.D.doneNeg _ _ _ _ _ q239
                                                                         (Tropic.X.NF.one q11) q193 :); (Tropic.Step.pos_one _ q240 :)
                                                                       have q243 := fun (q137 : ¬Tropic.Good q11 true true q128) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q241) (Tropic.X.Gap.pos _ _ q134 q137)
                                                                       have q248 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q249 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33 q109 q26 q107 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q34 q248 q106
                                                                       have q250 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q131 q130 q162 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q26 q107) (@Cash.Proof.z
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q150 q249 q106
                                                                       have q251 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q170 q107
                                                                       let q252 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q107 q170
                                                                       have q253 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q252
                                                                       have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q34 q251 q253
                                                                       have q255 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q162 q252
                                                                       have q256 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q254 q255
                                                                       have q258 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q170
                                                                       have q259 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q107 q170 q109 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q170 q248 q258
                                                                       have q260 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q226 q170
                                                                       have q261 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q112 q109 q162 q252 q226 q170 (@Cash.Proof.node (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11) q226 q170) q221 q259 q260
                                                                       have q263 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q193 q89 q106
                                                                       have q264 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q226 q170 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q131 q176) (@Cash.Proof.leaf
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q23) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                                         (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q263 q186 q106
                                                                       have q269 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q157 q81 q106
                                                                       have q271 := Tropic.X.D.good _ _ q53 _ _ _ q127 (Classical.byContradiction q243)
                                                                       have q272 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q248 q27
                                                                       have q273 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155 q26
                                                                       have q274 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155 q109 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q26 q107) q26
                                                                         (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155 q26) q272 q273
                                                                       have q276 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155
                                                                       have q277 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155 q26 q33 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q155 q32 q276
                                                                       have q280 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q11 _ q53 _ _ _ q29 q117) q118
                                                                       have q281 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33
                                                                       have q282 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q33 q170 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q23)
                                                                         (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q11)) q33 q24 q281
                                                                       have q290 := Tropic.checked q11 q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                                         (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 19 3)))))))) 19 rfl rfl
                                                                       have q292 := fun (q1 : ¬q8 = δz) => have q246 := (fun (q135 : Tropic.Good q11 true false q128) => have q244 := (Tropic.Step.sign_zero _ _ q135
                                                                         (Classical.byContradiction q243) :); have q245 := (@Iff.mpr _ (Tropic.Good q11 false false q128) q136 q244 :); (q1 q245 :) :);
                                                                         have q247 := (Tropic.X.D.good _ true q96 true _ _ q133 (Tropic.X.Gap.neg _ _ q134 q246) :); have q257 := (Tropic.X.D.plus _ _ _ _ _ _ q119
                                                                         (Tropic.X.D.negate _ _ _ _ _ q247 q250) q256 :); have q267 := (fun (q84 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q66 q78)) =>
                                                                         have q104 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q11 q66 q77 q84) :); have q111 := (Tropic.X.D.negate _ _ _ _ _
                                                                         (Tropic.X.D.good _ _ q96 _ _ _ q103 q104) q110 :); have q262 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q97 q111 q116) q257 q261 :);
                                                                         have q265 := (@Iff.mpr _ (Tropic.Good q11 true true q96) (@Tropic.Op.leSub q11 _ q5) (Tropic.X.D.doneNeg _ _ _ _ _ q262 q181 q264) :); (Iff.mp
                                                                         (@Tropic.Op.ltNot q11 q5 _) (@And.right _ _ (@Cash.NSARules.hyper_floor q5)) q265 :) :); have q268 := (Tropic.Step.of_zero _ _ true
                                                                         (Classical.byContradiction q267) :); have q270 := (Tropic.X.D.negate q11 true q53 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q72 q107) (@Cash.Proof.node
                                                                         (NSA.Obj.El q4) (Tropic.X.NF.setup q11) q155 q109) (Tropic.X.D.good _ _ q53 _ _ _ q83 q268) q269 :); have q275 := (Tropic.X.D.plus _ _ _ _ _ _ q270
                                                                         (Tropic.X.D.negate _ _ _ _ _ q271 q249) q274 :); have q286 := (fun (q65 : ¬Tropic.Cmp q11 q19 q53 q20) => have q278 := (Tropic.X.D.small q11 true q53 true q20 q170
                                                                         (Tropic.X.NF.atom q11 q20) q65 :); have q279 := (Tropic.X.D.negate q11 true q53 q170 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q11)
                                                                         (⟨0, 1, 0⟩) q23) q278 q186 :); have q283 := (Tropic.X.D.plus _ _ _ _ _ _ q275 (Tropic.X.D.plus _ _ _ _ _ _ q279 q280 q282) q277 :);
                                                                         have q284 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q11 q17 q53 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q283 q73 q153) :);
                                                                         (Tropic.Step.prod_nz q11 q17 q17 q53 rfl q52 q52 q284 :) :); have q287 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q54 3 q53 19 rfl rfl) _ _
                                                                         (Tropic.spot_intro q11 q54 1 q20 19 rfl rfl) (Classical.byContradiction q286) (Tropic.Step.prod_nz q11 q17 q17 q53 rfl q52 q52) (Tropic.Mag.rootMark q11 q19) :);
                                                                         have q288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q54 q19 _ (@Tropic.Mag.weak q11 q54 q19 q19 q20 _ (@Tropic.spot_intro q11 q54 1 q20 19 rfl rfl) q21 _
                                                                         (Tropic.spot_intro q11 q54 4 q21 19 rfl rfl) (Classical.byContradiction q40) q43 (Tropic.Mag.rootMark q11 q19)) 2) _ q287 :); have q289 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.times _ _ _ _ q64 2) _ q288 :); have q291 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q54 0 q12 19 rfl rfl) _ _
                                                                         (Tropic.spot_intro q11 q54 1 q20 19 rfl rfl) q142 q14 _ (Tropic.Mag.plus _ _ _ _ q57 _ q289) q290 :); (Tropic.Mag.finish _ _ q291 :)
                                                                       exact Classical.byContradiction q292)
@[simp] theorem bucket_neg : bucket (-1) = -δz := by rw [bucket_formula]; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := δz * δz
                                                                           let q3 := -q2
                                                                           let q4 := fixed ℝ
                                                                           let q5 : (NSA.Obj.El q4) := -1
                                                                           let q6 := δ * q5
                                                                           let q7 := hfloor q6
                                                                           let q8 := max q3 q7
                                                                           let q9 := min q2 q8
                                                                           have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q12 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                                           let q13 := Tropic.Step.two q12
                                                                           let q14 := Tropic.Step.one q12
                                                                           let q16 := Q 503500000
                                                                           let q17 := Tropic.Step.zero q12
                                                                           have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q19 := Tropic.X.NF.sub _ q17 _ q5 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) _ _ (Tropic.Op.negRow q12 q14) rfl (Tropic.X.NF.one q12) q18
                                                                           let q20 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q16 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           have q21 := @Cash.Proof.epsR (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q20
                                                                           have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                                                                           let q23 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q20
                                                                           let q24 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           let q25 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q20
                                                                           have q26 := Tropic.X.NF.mul q12 q16 q5 q6 q23 q24 q25 rfl (Tropic.X.NF.atom q12 q16) q19 q22
                                                                           have q28 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q31 := fun (q15 : ¬Tropic.Cmp q12 q13 q16 q6) => have q27 := (Tropic.X.D.small q12 false q16 true q6 q25 q26 q15 :); have q29 := (Tropic.X.D.donePos _ _ _ _
                                                                             (Tropic.X.D.negate _ _ _ _ _ q27 q28) (Tropic.X.NF.atom q12 q16) :);
                                                                             (@Iff.mp (0 < q16) (¬Tropic.Good q12 true true q16) (Tropic.Op.ltNot q12 q17 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q16 true q29) :)
                                                                           have q34 := fun (q32 : Tropic.Good q12 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q12 true true q16) (Tropic.Op.ltNot q12 q17 q16) (@And.left _ _
                                                                             (@Q_large _)) (Tropic.Step.of_zero q12 q16 true q32)
                                                                           have q36 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q39 := fun (q10 : ¬Tropic.Cmp q12 q13 q5 q14) => have q35 := (Tropic.X.D.small _ false _ true q14 _ (Tropic.X.NF.one q12) q10 :);
                                                                             have q37 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q35 q36) q19 :);
                                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 (Tropic.Step.prod_right q12 q16 q5 q6 rfl q37) :)
                                                                           have q42 := fun (q40 : Tropic.Good q12 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34
                                                                             (Tropic.Step.prod_right q12 q16 q5 q6 rfl q40)
                                                                           have q43 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q42
                                                                           let q45 := QN 503500000
                                                                           let q46 : (Hy ℝ) := hintCast (hnatCast q45)
                                                                           let q48 : (Hy ℝ) := hnatCast q45
                                                                           let q49 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q48 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           let q50 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q49
                                                                           have q51 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50
                                                                           have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q28 q51
                                                                           have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q48 q16) (Tropic.X.NF.atom q12 q48) (Tropic.X.NF.atom q12 q16) q52
                                                                           have q54 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q48 q16) (@QN_cast _))
                                                                           have q56 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           let q57 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q49
                                                                           have q58 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q59 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q25
                                                                           have q60 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q25 q57 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q25 q58 q59
                                                                           have q64 := fun (q47 : ¬Tropic.Cmp q12 q13 q16 q48) => have q55 := (Tropic.X.D.small q12 true q16 true q48 q50 (Tropic.X.NF.atom q12 q48) q47 :);
                                                                             have q61 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q12 true q16 q50 q57 q55 q56) (Tropic.X.D.good _ _ q16 _ _ _ q53 q54) q60 :);
                                                                             have q62 := (Tropic.X.D.doneNeg _ _ _ _ _ q61 (Tropic.X.NF.atom q12 q16) q28 :);
                                                                             (@Iff.mp (0 < q16) (¬Tropic.Good q12 true true q16) (Tropic.Op.ltNot q12 q17 q16) (@And.left _ _ (@Q_large _)) q62 :)
                                                                           have q65 := Tropic.Op.aliasEq q12 q46 q48 (Cash.NSARules.int_nat q45)
                                                                           have q66 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q49
                                                                           have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 (@Eq.refl Bool true)
                                                                           have q68 := Tropic.X.NF.scale q12 q48 q46 q50 q50 0 1 0 0 (@Eq.refl Bool true) q65 (Tropic.X.NF.atom q12 q48) q67
                                                                           have q73 := fun (q44 : Tropic.Good q12 false false q46) => have q69 := (Tropic.X.D.good q12 true q48 true q46 q50 q68 (Tropic.Step.of_zero q12 q46 true q44) :);
                                                                             have q70 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q69 q56) (Tropic.X.NF.atom q12 q48) q58 :); have q71 := (Tropic.Step.sign_zero q12 q48
                                                                             (Cash.NSARules.nat_nonneg q45) q70 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q34 q71 :)
                                                                           let q74 : (Hy ℝ) := hintCast δz * hintCast δz
                                                                           let q75 : (Tropic.Basis q12) := { base := 19, env := Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q16) (Tropic.fork q12 2 (fun h => q46)
                                                                             (Tropic.fork q12 3 (fun h => q74) fun h => q48)) }
                                                                           have q76 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q75 2 q46 19 rfl rfl) _ _ (Tropic.spot_intro q12 q75 2 q46 19 rfl rfl) _ _
                                                                             (Tropic.spot_intro q12 q75 3 q74 19 rfl rfl) (@Eq.refl (NSA.Obj.El q4) q74) (Tropic.Step.prod_nz q12 q46 q46 q74 rfl q73 q73)
                                                                           have q77 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q76)
                                                                           have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q13 _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 0 q14 19 rfl rfl))) _ q77
                                                                           have q83 := fun (q79 : ¬Tropic.Cmp q12 q13 q48 q46) => have q80 := (Tropic.X.D.small q12 false q48 false q46 q50 q68 q79 :);
                                                                             have q81 := (Tropic.X.D.donePos _ _ _ _ q80 (Tropic.X.NF.atom q12 q48) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q34 q81 :)
                                                                           have q84 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q34
                                                                           have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q75 4 q48 19 rfl rfl) _ _ (Tropic.spot_intro q12 q75 2 q46 19 rfl rfl)
                                                                             (Classical.byContradiction q83) q84 (Tropic.Mag.rootMark q12 q13)
                                                                           have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q75 0 q14 19 rfl rfl)
                                                                           have q89 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q16 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                           have q90 := Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q12 q75 0 q14 19 rfl rfl) _ _ (Tropic.spot_intro q12 q75 1 q16 19 rfl rfl) q89 q43
                                                                           have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q88) _ (Tropic.Mag.plus _ _ _ _ q77 _ q90)
                                                                           have q93 := Tropic.checked q12 q75 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 19 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))))) 19 rfl rfl
                                                                           have q95 := fun (q87 : Tropic.Cmp q12 q13 q74 q14) => have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q85 2) _ (@Tropic.Mag.plus q12 q75 q13 _
                                                                             (@Tropic.Mag.times q12 q75 q13 _ (@Tropic.Mag.weak q12 q75 q13 q13 q16 _ (Tropic.spot_intro q12 q75 1 q16 19 rfl rfl) q48 _
                                                                             (Tropic.spot_intro q12 q75 4 q48 19 rfl rfl) (Classical.byContradiction q64) q34 (Tropic.Mag.rootMark q12 q13)) 2) _ (@Tropic.Mag.weak q12 q75 q13 q13 q74 _
                                                                             (Tropic.spot_intro q12 q75 3 q74 19 rfl rfl) q14 _ (Tropic.spot_intro q12 q75 0 q14 19 rfl rfl) q87 (Tropic.Step.prod_nz q12 q46 q46 q74 rfl q73 q73)
                                                                             (Tropic.Mag.rootMark q12 q13))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q75 0 q14 19 rfl rfl) _ _
                                                                             (Tropic.spot_intro q12 q75 1 q16 19 rfl rfl) q89 q43 _ (Tropic.Mag.plus _ _ _ _ q91 _ q92) q93 :); (Tropic.Mag.finish _ _ q94 :)
                                                                           have q96 := Tropic.X.D.small _ true _ true q14 _ (Tropic.X.NF.one q12) q95
                                                                           let q97 : (Hy ℝ) := hintCast q3
                                                                           let q98 : (Hy ℝ) := hintCast q2
                                                                           have q99 := Tropic.Op.aliasEq q12 q97 (-q98) (Cash.NSARules.int_neg q2)
                                                                           have q100 := Tropic.Op.aliasEq q12 q98 q74 (Cash.NSARules.int_mul δz δz)
                                                                           have q101 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           have q102 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q48 _ _ _ 1 1 q101
                                                                           have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                                           let q104 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q48 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           let q105 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q104
                                                                           have q106 := Tropic.X.NF.mul q12 q46 q46 q74 q50 q50 q105 (@Eq.refl (NSA.Obj.El q4) q74) q68 q68 q103
                                                                           have q107 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q104
                                                                           have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 (@Eq.refl Bool true)
                                                                           have q109 := Tropic.X.NF.scale q12 q74 q98 q105 q105 0 1 0 0 (@Eq.refl Bool true) q100 q106 q108
                                                                           have q110 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q111 := Tropic.X.NF.sub _ q17 _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) _ _ (Tropic.Op.negRow q12 q98) (@Eq.refl
                                                                             (NSA.Obj.El q4) q17) q109 q110
                                                                           have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q107 rfl
                                                                           let q113 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q104
                                                                           have q114 := Tropic.X.NF.scale q12 (-q98) q97 q113 q113 0 1 0 0 (@Eq.refl Bool true) q99 q111 q112
                                                                           let q115 : (Hy ℝ) := hintCast q7
                                                                           let q116 := max q97 q115
                                                                           have q117 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           let q118 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q116 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           let q119 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q118
                                                                           have q120 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119
                                                                           have q121 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q117 q120
                                                                           have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q116 q97) (Tropic.X.NF.atom q12 q116) q114 q121
                                                                           let q124 := Tropic.Op.sub q12 q116 q97
                                                                           let q125 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q115 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           have q126 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q127 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q126 q120
                                                                           have q128 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q116 q115) (Tropic.X.NF.atom q12 q116) (Tropic.X.NF.atom q12 q115) q127
                                                                           let q129 := q115 + 1
                                                                           let q130 := Tropic.Op.sub q12 q129 q6
                                                                           have q131 := Tropic.X.D.good _ true q130 false _ _ q128 (Tropic.Op.maxY q12 q97 q115)
                                                                           let q132 : (Hy ℝ) := hintCast q8
                                                                           let q133 := min q98 q132
                                                                           have q134 := Tropic.Op.aliasEq q12 q132 q116 (Cash.NSARules.int_max q3 q7)
                                                                           have q135 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q118
                                                                           have q136 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 (@Eq.refl Bool true)
                                                                           have q137 := Tropic.X.NF.scale q12 q116 q132 q119 q119 0 1 0 0 (@Eq.refl Bool true) q134 (Tropic.X.NF.atom q12 q116) q136
                                                                           let q138 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q133 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           have q139 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q139 q120
                                                                           have q141 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q132 q133) q137 (Tropic.X.NF.atom q12 q133) q140
                                                                           have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q135 rfl
                                                                           have q145 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q125
                                                                           have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q145 (@Eq.refl Bool true)
                                                                           let q147 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 2, 0⟩) q118
                                                                           let q148 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) q125
                                                                           have q149 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q147 q148
                                                                           have q150 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q144 q146 q149
                                                                           have q152 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q105
                                                                           have q153 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q139 q152
                                                                           have q154 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q98 q133) q109 (Tropic.X.NF.atom q12 q133) q153
                                                                           have q155 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q117 q139 q155
                                                                           have q158 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q148 q113
                                                                           let q159 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q148 q113
                                                                           have q160 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q147 q159
                                                                           have q161 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q158 q160
                                                                           let q162 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q138
                                                                           have q163 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q147 q159) q162
                                                                           have q164 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q161 q163
                                                                           have q167 := fun (q165 : ¬Tropic.Good q12 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q12 true true q16) (Tropic.Op.ltNot q12 q17 q16) (@And.left _ _
                                                                             (@Q_large _)) (Tropic.Step.sign_cover _ _ q165)
                                                                           have q168 := Tropic.X.D.good _ _ q124 _ _ q23 (Tropic.X.NF.atom q12 q16) (Classical.byContradiction q167)
                                                                           have q169 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q20
                                                                           have q170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q169 rfl
                                                                           have q171 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           let q172 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q125
                                                                           have q173 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172
                                                                           have q174 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q171 q173
                                                                           have q175 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q115 q6) (Tropic.X.NF.atom q12 q115) q26 q174
                                                                           have q176 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q115 q6)) (Tropic.Op.leSub q12 q115 q6) (@And.left _ _ (@Cash.NSARules.hyper_floor q6))
                                                                           have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q145 rfl
                                                                           have q178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q169 rfl
                                                                           let q179 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 2, 0⟩) q125
                                                                           have q180 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q179 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 2, 0⟩) q20)
                                                                           have q181 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q177 q178 q180
                                                                           have q182 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q124 _ _ _ q175 q176) q181
                                                                           have q183 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                           have q184 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q179
                                                                           have q185 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q179 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 2, 0⟩) q20)
                                                                             (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) q20) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q179 q183 q184
                                                                           have q186 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q168 q170) q182 q185
                                                                           have q187 := Tropic.X.D.good _ true q124 false _ _ q141 (Tropic.Op.minY q12 q98 q132)
                                                                           have q188 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q179
                                                                           let q189 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q138
                                                                           have q190 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q179) q189
                                                                           have q191 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q188 q190
                                                                           have q192 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q193 := @Cash.Proof.aLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q118 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q194 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q125 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                           have q195 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q113
                                                                           have q196 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q148 q113 q179 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q113 q194 q195
                                                                           let q197 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q118
                                                                           have q198 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q113
                                                                           have q199 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q193 q196 q198
                                                                           have q200 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q113)
                                                                           have q201 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q199 q192 q200
                                                                           have q203 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q204 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q113 q119 q105 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z
                                                                             (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q203 q110 q155
                                                                           have q210 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q211 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q189 q197 q162 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z
                                                                             (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q210 q139 q155
                                                                           let q213 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q125
                                                                           have q214 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q213
                                                                           have q215 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q210 q214
                                                                           have q216 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q213 q162
                                                                           have q217 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q215 q216
                                                                           let q218 : (Hy ℝ) := hintCast (-δz)
                                                                           have q219 := Tropic.Op.aliasEq q12 q218 (-hintCast δz) (Cash.NSARules.int_neg δz)
                                                                           have q220 := Tropic.X.NF.sub _ q17 _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) _ _ (Tropic.Op.negRow q12 q46) rfl q68 q58
                                                                           have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q66 rfl
                                                                           have q222 := Tropic.X.NF.scale q12 (-hintCast δz) q218 q57 q57 0 1 0 0 (@Eq.refl Bool true) q219 q220 q221
                                                                           have q223 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q162
                                                                           have q224 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q162 q57 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q162 q56 q223
                                                                           let q225 : (Hy ℝ) := hintCast q9
                                                                           have q226 := Tropic.Op.aliasEq q12 q225 q133 (Cash.NSARules.int_min q2 q8)
                                                                           have q227 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q138
                                                                           have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q227 (@Eq.refl Bool true)
                                                                           have q229 := Tropic.X.NF.scale q12 q133 q225 q162 q162 0 1 0 0 (@Eq.refl Bool true) q226 (Tropic.X.NF.atom q12 q133) q228
                                                                           have q230 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q225 q218) q229 q222 q224
                                                                           let q231 := Tropic.Op.sub q12 q225 q218
                                                                           have q232 := @Eq.refl (NSA.Obj.El q4) (Tropic.Op.add q12 q231 q14)
                                                                           let q233 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q162
                                                                           let q234 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q12))
                                                                           have q235 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q233 q234
                                                                           have q236 := Tropic.X.NF.add _ _ _ _ _ _ _ q232 q230 (Tropic.X.NF.one q12) q235
                                                                           have q237 := Tropic.X.Map.gap q12 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q9 (-δz) rfl
                                                                           have q239 := Tropic.X.Map.eq q12 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q9 (-δz)
                                                                           have q244 := Tropic.X.D.good q12 true q6 false q16 q23 (Tropic.X.NF.atom q12 q16) (Classical.byContradiction q167)
                                                                           have q247 := fun (q242 : Tropic.Good q12 true false q5) => have q243 := (Tropic.Step.prod_sign q12 q16 q5 q6 rfl false false
                                                                             (Classical.byContradiction q167) q242 :); have q245 := (Tropic.Step.sign_zero _ _ q243 (Tropic.X.D.doneNeg _ _ _ _ _ q244 q26 q171) :);
                                                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 q245 :)
                                                                           have q248 := Tropic.X.D.good q12 true q14 true q5 q24 q19 (Tropic.Step.sign_cover _ _ q247)
                                                                           have q249 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q248 q18) (Tropic.X.NF.one q12)
                                                                           have q250 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q210 q126 q155
                                                                           have q252 := Tropic.X.D.good _ true q14 false _ _ q141 (Tropic.Op.minY q12 q98 q132)
                                                                           have q253 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172
                                                                           have q254 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q172 q119 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q172 q203 q253
                                                                           have q255 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172 q189
                                                                           have q256 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q189 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q172) q172
                                                                             (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172 q189) q254 q255
                                                                           have q257 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q48 q16) (@QN_cast _))
                                                                           have q258 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q56 q28 q155
                                                                           have q259 := Tropic.X.D.negate q12 true q14 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q25) (@Cash.Proof.node (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12) q57 q23) (Tropic.X.D.good _ _ q14 _ _ _ q53 q257) q258
                                                                           have q260 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q233
                                                                           have q261 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q233 q234 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q233 q18 q260
                                                                           have q262 := Tropic.X.NF.sub q12 q231 q14 (Tropic.Op.sub q12 q231 q14) q233 q234 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q233)
                                                                             (Tropic.Op.subRow q12 q231 q14) q230 (Tropic.X.NF.one q12) q261
                                                                           have q263 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q264 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172 q23 q213 q25 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z
                                                                             (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q263 q171 q155
                                                                           have q265 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q175 q176) q264
                                                                           have q266 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q213 q24
                                                                           have q267 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q25 q162
                                                                           let q268 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q162 q25
                                                                           have q269 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q268
                                                                           have q270 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q267 q269
                                                                           let q271 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q213
                                                                           have q272 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q268)
                                                                           have q273 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q266 q270 q272
                                                                           have q275 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q162
                                                                           have q276 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q162 q25 q23 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q162 q171 q275
                                                                           have q277 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q57 q23 q50 q268 (@Cash.Proof.z (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12)) q162 q162 q58 q276 q223
                                                                           have q278 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 q162
                                                                           have q279 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q50 q268) (@Cash.Proof.node
                                                                             (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q57 q23) q162 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 q162) q277 q278
                                                                           have q280 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24
                                                                           have q281 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q263 q280
                                                                           have q282 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172 q189 q271 q162 q24 (@Cash.Proof.z (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12)) q24 q281 q139 q280
                                                                           have q293 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q56 q192 q155
                                                                           have q294 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q234 q233 q24 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q57 q189)
                                                                             (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12)) q36 q293 q155
                                                                           have q295 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q25 q189
                                                                           let q296 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q189 q25
                                                                           have q297 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q296
                                                                           have q298 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q56 q295 q297
                                                                           have q299 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q296
                                                                           have q300 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q298 q299
                                                                           have q302 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q192 q59
                                                                           have q303 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 q25
                                                                           have q304 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q213 q162 q24 q296 q271 q25 (@Cash.Proof.node (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12) q271 q25) q266 q302 q303
                                                                           have q306 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172 q234
                                                                           have q307 := Tropic.X.NF.add _ q115 q14 q129 _ _ _ (@Eq.refl (NSA.Obj.El q4) q129) (Tropic.X.NF.atom q12 q115) (Tropic.X.NF.one q12) q306
                                                                           have q308 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q234 q172)
                                                                           have q309 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q171 q308
                                                                           have q310 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q129 q6) q307 q26 q309
                                                                           have q311 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q18 q126 q155
                                                                           have q312 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 q25 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q234 q172) q23
                                                                             (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12)) q311 q28 q155
                                                                           have q317 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q210 q117 q155
                                                                           have q319 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q197
                                                                           have q320 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q197) q113
                                                                           have q321 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q319 q320
                                                                           have q326 := fun (q324 : ¬Tropic.Good q12 true false q130) => Iff.mp (Tropic.Op.ltNot q12 q6 q129) (@And.right _ _ (@Cash.NSARules.hyper_floor q6)) (@Iff.mpr _ _
                                                                             (@Tropic.Op.leSub q12 q129 q6) (@Tropic.Step.sign_cover q12 q130 q324))
                                                                           have q327 := Tropic.X.D.good _ _ q74 _ _ _ q310 (Classical.byContradiction q326)
                                                                           have q328 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q28 q308
                                                                           have q330 := Tropic.X.D.good _ true q74 false _ _ q128 (Tropic.Op.maxY q12 q97 q115)
                                                                           have q331 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q234
                                                                           have q332 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q234 q119)
                                                                           have q333 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q331 q126 q332
                                                                           have q334 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q18 q203 q155
                                                                           have q335 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q24 q197) q113 (@Cash.Proof.node
                                                                             (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q234 q119) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q12)) q113 q334 q195
                                                                           have q343 := Tropic.checked q12 q75 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                                             (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 19 3)))))))) 19 rfl rfl
                                                                           have q345 := fun (q1 : ¬q9 = -δz) => have q315 := (fun (q123 : ¬Tropic.Good q12 false false q124) => have q143 := (Tropic.Step.of_zero _ _ true
                                                                             (Tropic.Op.maxComp q12 q97 q115 q123) :); have q151 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q124 _ _ _ q128 q143) q150 :); have q207 := (fun
                                                                             (q142 : ¬Tropic.Cmp q12 q13 q124 (Tropic.Op.sub q12 q98 q133)) => have q157 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q154 q142) q156 :);
                                                                             have q202 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q151 q157 q164) (Tropic.X.D.plus _ _ _ _ _ _ q187 q186 q191) q201 :);
                                                                             have q205 := (Tropic.X.D.doneNeg q12 true q124 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q113) (@Cash.Proof.node (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12) q119 q105) q202 q122 q204 :); have q206 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q12 q97 q115) q205 :); (q123 q206 :) :);
                                                                             have q208 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q207) q123 :); have q209 := (Tropic.Step.of_zero _ _ true
                                                                             (Tropic.Op.minComp q12 q98 q132 q208) :); have q212 := (Tropic.X.D.negate q12 true q130 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q189)
                                                                             (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q197 q162) (Tropic.X.D.good _ _ q130 _ _ _ q141 q209) q211 :); have q251 := (Tropic.X.D.negate _ _ _ _ _
                                                                             (Tropic.X.D.good _ _ q14 _ _ _ q128 q143) q250 :); have q286 := (fun (q241 : ¬Tropic.Promo q12 false q14 (Tropic.Op.sub q12 q231 q14)) =>
                                                                             have q274 := (Tropic.X.D.plus _ _ _ _ _ _ q265 (Tropic.X.D.lack _ _ _ _ _ q262 q241) q273 :); have q283 := (Tropic.X.D.plus q12 true q14 (@Cash.Proof.node
                                                                             (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q172 q189) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q271 q162) q24
                                                                             (Tropic.X.D.plus _ _ _ _ _ _ q251 q252 q256) (Tropic.X.D.plus _ _ _ _ _ _ q259 q274 q279) q282 :); have q284 := (Tropic.X.D.doneNeg _ _ _ _ _ q283
                                                                             (Tropic.X.NF.one q12) q18 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q42 (Tropic.Step.sign_zero _ _ q249 q284) :) :); have q288 := (fun
                                                                             (q240 : ¬Tropic.Good q12 true true q231) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q286) (Tropic.X.Gap.pos _ _ q237 q240) :); have q291 := (fun
                                                                             (q238 : Tropic.Good q12 true false q231) => have q289 := (Tropic.Step.sign_zero _ _ q238 (Classical.byContradiction q288) :); have q290 := (@Iff.mpr _
                                                                             (Tropic.Good q12 false false q231) q239 q289 :); (q1 q290 :) :); have q292 := (Tropic.X.D.good _ true q130 true _ _ q236 (Tropic.X.Gap.neg _ _ q237 q291) :);
                                                                             have q301 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q130 _ _ _ q53 q54) (Tropic.X.D.negate _ _ _ _ _ q292 q294) q300 :);
                                                                             have q305 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q131 q212 q217) q301 q304 :); have q313 := (@Iff.mpr _ (Tropic.Good q12 true true q130)
                                                                             (@Tropic.Op.leSub q12 _ q6) (Tropic.X.D.doneNeg _ _ _ _ _ q305 q310 q312) :); (Iff.mp (@Tropic.Op.ltNot q12 q6 _) (@And.right _ _
                                                                             (@Cash.NSARules.hyper_floor q6)) q313 :) :); have q316 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q315) :);
                                                                             have q318 := (Tropic.X.D.negate q12 true q74 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q12) q119 q105) (@Cash.Proof.node (NSA.Obj.El q4)
                                                                             (Tropic.X.NF.setup q12) q197 q113) (Tropic.X.D.good _ _ q74 _ _ _ q122 q316) q317 :); have q322 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                             (Tropic.X.D.negate _ _ _ _ _ q96 q36) q318 q321 :); have q339 := (fun (q86 : ¬Tropic.Cmp q12 q13 q74 q16) =>
                                                                             have q323 := (Tropic.X.D.small q12 true q74 true q16 q23 (Tropic.X.NF.atom q12 q16) q86 :); have q329 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                             (Tropic.X.D.negate q12 true q74 q23 q25 q323 q171) q327 q328 :); have q336 := (Tropic.X.D.plus _ _ _ _ _ _ q322
                                                                             (Tropic.X.D.plus _ _ _ _ _ _ q330 q329 q333) q335 :); have q337 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q12 q46 q74 rfl)
                                                                             (Tropic.X.D.doneNeg _ _ _ _ _ q336 q106 q110) :); (Tropic.Step.prod_nz q12 q46 q46 q74 rfl q73 q73 q337 :) :); have q340 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q12 q75 3 q74 19 rfl rfl) _ _ (Tropic.spot_intro q12 q75 1 q16 19 rfl rfl) (Classical.byContradiction q339)
                                                                             (Tropic.Step.prod_nz q12 q46 q46 q74 rfl q73 q73) (Tropic.Mag.rootMark q12 q13) :); have q341 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q75 q13 _
                                                                             (@Tropic.Mag.weak q12 q75 q13 q13 q16 _ (@Tropic.spot_intro q12 q75 1 q16 19 rfl rfl) q48 _ (Tropic.spot_intro q12 q75 4 q48 19 rfl rfl)
                                                                             (Classical.byContradiction q64) q34 (Tropic.Mag.rootMark q12 q13)) 2) _ q340 :); have q342 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q85 2) _ q341 :);
                                                                             have q344 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q75 0 q14 19 rfl rfl) _ _ (Tropic.spot_intro q12 q75 1 q16 19 rfl rfl) q89 q43 _
                                                                             (Tropic.Mag.plus _ _ _ _ q78 _ q342) q343 :); (Tropic.Mag.finish _ _ q344 :)
                                                                           exact Classical.byContradiction q345)

theorem point_near {v : Temp I} (m : ∀ i, accuracy.Mod (v i)) (i) :
    v i =ₐ[accuracy.v] point (quant v) i := by
  rw [point_apply,quant_apply]; exact bucket_close (m i)

variable (e : Seats I)

theorem stamp_valid (v : Temp I) : Valid (stamp e (quant v)) := by
  intro b
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp; (set_option backward.isDefEq.respectTransparency false in
           let q2 := fixed ℝ
           let q3 := bucket (ieval v i)
           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q5 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
           let q6 := Tropic.Step.zero q5
           let q7 := Q 503600000
           let q8 : (Hy ℝ) := hintCast |q3|
           let q9 : (Hy ℝ) := hintCast (hnatCast cap)
           let q10 : (Hy ℝ) := |hintCast q3|
           have q11 := Tropic.Op.aliasEq q5 q8 q10 (Cash.NSARules.int_abs q3)
           let q12 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           have q13 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q12
           have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
           let q15 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q12
           have q16 := Tropic.X.NF.scale q5 q10 q8 q15 q15 0 1 0 0 (@Eq.refl Bool true) q11 (Tropic.X.NF.atom q5 q10) q14
           let q17 : (Hy ℝ) := hnatCast (QN 503600000)
           have q18 := Tropic.Op.aliasEq q5 q9 q17 (Cash.NSARules.int_nat cap)
           let q19 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           have q20 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q19
           have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 (@Eq.refl Bool true)
           let q22 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q19
           have q23 := Tropic.X.NF.scale q5 q17 q9 q22 q22 0 1 0 0 (@Eq.refl Bool true) q18 (Tropic.X.NF.atom q5 q17) q21
           have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q25 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q15
           have q26 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q19) q15 q22 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) q15 q24 q25
           have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q9) q16 q23 q26
           let q32 : (Hy ℝ) := hintCast δz * hintCast δz
           let q33 := QN 503500000
           let q34 : (Hy ℝ) := hintCast (hnatCast q33)
           let q35 : (Hy ℝ) := hnatCast q33
           have q36 := Tropic.Op.aliasEq q5 q34 q35 (Cash.NSARules.int_nat q33)
           let q37 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           have q38 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q37
           have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
           let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q37
           have q41 := Tropic.X.NF.scale q5 q35 q34 q40 q40 0 1 0 0 (@Eq.refl Bool true) q36 (Tropic.X.NF.atom q5 q35) q39
           have q42 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           have q43 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q35 _ _ _ 1 1 q42
           have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
           let q45 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q35 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           let q46 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q45
           have q47 := Tropic.X.NF.mul q5 q34 q34 q32 q40 q40 q46 (@Eq.refl (NSA.Obj.El q2) q32) q41 q41 q44
           let q49 := Tropic.Step.two q5
           have q50 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 503600000 rfl
           let q51 := Q 503500000
           let q52 := Tropic.Step.one q5
           have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q51 q7 q52) (@Iff.refl _) (Q_gap q50)
           have q54 := Tropic.X.D.good q5 true q34 false q35 q40 (Tropic.X.NF.atom q5 q35) (Cash.NSARules.nat_nonneg q33)
           have q58 := fun (q56 : Tropic.Good q5 false false q52) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q56)
           have q61 := fun (q59 : Tropic.Good q5 false false q51) => @Iff.mp (0 < q51) (¬Tropic.Good q5 true true q51) (Tropic.Op.ltNot q5 q6 q51) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q51 true q59)
           let q62 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q52) (Tropic.fork q5 1 (fun h => q51) fun h => Tropic.Step.cost q5 q51)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q7) fun h =>
             q34) (Tropic.fork q5 5 (fun h => q32) fun h => q35)) }
           have q63 := Tropic.spot_intro q5 q62 2 (Tropic.Step.cost q5 q51) 23 rfl rfl
           let q64 := Tropic.Mag.join q5 q49 q51
           have q65 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q64)
           have q66 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q5 q62 1 q51 23 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q5 q51) q61 q65
           have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q51 _ (@Tropic.spot_intro q5 _ 2 _ 23 rfl rfl) (@Tropic.Mag.rightMark q5 _ q49 q51 (@Tropic.Mag.rootMark q5 _))) _ q66
           have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q52 23 rfl rfl))) _ q67
           have q69 := @Iff.mp _ (¬Tropic.Cmp q5 q49 q51 q52) (@Iff.refl _) (@And.right _ _ (@Q_large _))
           have q70 := Tropic.checked q5 q62 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
           have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q62 0 q52 23 rfl rfl) _ _ (Tropic.spot_intro q5 q62 1 q51 23 rfl rfl) q69 q58 _ q68 q70
           have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q62 0 q52 23 rfl rfl)
           have q76 := fun (q74 : ¬Tropic.Good q5 true false q51) => @Iff.mp (0 < q51) (¬Tropic.Good q5 true true q51) (Tropic.Op.ltNot q5 q6 q51) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q74)
           let q77 := Tropic.Op.mul q5 q35 q51
           have q78 := Tropic.Step.prod_sign q5 q35 q51 q77 (@Eq.refl (NSA.Obj.El q2) q77) false false (Cash.NSARules.nat_nonneg q33) (Classical.byContradiction q76)
           have q79 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q88 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q64)
           have q89 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q63 q88) 2
           let q103 : (Hy ℝ) := hintCast (δz * δz)
           have q104 := Tropic.Op.aliasEq q5 q103 q32 (Cash.NSARules.int_mul δz δz)
           have q105 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q45
           have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
           have q107 := Tropic.X.NF.scale q5 q32 q103 q46 q46 0 1 0 0 (@Eq.refl Bool true) q104 q47 q106
           have q108 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q109 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q15
           let q110 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q45
           have q111 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q15 q110 q46 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) q15 q108 q109
           have q112 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q103) q16 q107 q111
           have q113 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|q3|) (δz * δz)
           have q114 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q8 q103)) q113 (bucket_bound (ieval v i))
           have q115 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q116 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           have q117 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q15 q110 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q12) q46 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (@Cash.Proof.z
             (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) q115 q108 q116
           have q118 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q112 q114) q117
           have q119 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q120 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q22
           let q121 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))
           have q122 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q22 q121 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q7 (nat_lit 1)
             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) q22 q119 q120
           have q123 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q17 q7) (Tropic.X.NF.atom q5 q17) (Tropic.X.NF.atom q5 q7) q122
           have q124 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q7) (@QN_cast _))
           let q125 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q12) q46
           have q126 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q125 q22
           have q127 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q22 q125) q121
           have q128 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q126 q127
           have q129 := Tropic.X.D.plus _ _ _ _ _ _ q118 (Tropic.X.D.good _ _ q7 _ _ _ q123 q124) q128
           have q131 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q132 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q15 q110
           have q133 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q19) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q15 q110)
           have q134 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q132 q133
           have q136 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q121
           have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q24 q117 q116
           have q138 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q136
           let q144 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
           have q145 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q146 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q40
           have q147 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q145 q146
           have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q35 q51) (Tropic.X.NF.atom q5 q35) (Tropic.X.NF.atom q5 q51) q147
           have q149 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q35 q51) (@QN_cast _))
           have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q145 q81 q116
           have q151 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q35 _ _ _ q148 q149) q150
           have q152 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q154 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q37)
           have q155 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q145 q154
           have q177 := fun (q1 : ¬|q3| ≤ hnatCast cap) => have q30 := (fun (q28 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q8 q9)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _) (@Tropic.Step.sign_cover q5 _ q28)) :);
             have q31 := (Tropic.X.D.good _ _ q7 _ _ _ q27 (Classical.byContradiction q30) :); have q141 := (fun (q102 : ¬Tropic.Cmp q5 q49 q7 q32) => have q130 := (Tropic.X.D.small q5 true q7 true q32 q46 q47 q102 :);
             have q135 := (Tropic.X.D.plus _ _ _ _ _ _ q31 (Tropic.X.D.negate q5 true q7 q46 q110 q130 q131) q134 :); have q139 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q135 q129 q138) (Tropic.X.NF.atom q5 q7) q119 :);
             (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _)) q139 :) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q62 3 q7 23 rfl rfl) _ _
             (Tropic.spot_intro q5 q62 5 q32 23 rfl rfl) (Classical.byContradiction q141) (Tropic.Step.cmp_z _ _ _ _ q53) q65 :); have q166 := (fun (q55 : ¬Tropic.Good q5 false false q35) => have q86 := (fun
             (q73 : Tropic.Good q5 false false q34) => have q80 := (Tropic.X.D.good q5 true q35 true q34 q40 q41 (Tropic.Step.of_zero q5 q34 true q73) :); have q82 := (Tropic.X.D.negate q5 true q35 q40 (@Cash.Proof.leaf (NSA.Obj.El q2)
             (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q37) q80 q81 :); have q83 := (Tropic.X.D.doneNeg _ _ _ _ _ q82 (Tropic.X.NF.atom q5 q35) q79 :); have q84 := (Tropic.Step.prod_sign _ _ _ q77 rfl _ _ q83 (Classical.byContradiction q76) :);
             (Tropic.Step.prod_nz q5 q35 q51 q77 (@Eq.refl (NSA.Obj.El q2) q77) q55 q61 (Tropic.Step.sign_zero _ _ q78 q84) :) :); have q87 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q62 4 q34 23 rfl rfl) _ _
             (Tropic.spot_intro q5 q62 4 q34 23 rfl rfl) _ _ (Tropic.spot_intro q5 q62 5 q32 23 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q32) (Tropic.Step.prod_nz q5 q34 q34 q32 rfl q86 q86) :); have q90 := (Tropic.Mag.plus _ _ _ _
             (Tropic.Mag.ofUnit _ _ q64 _ q87) _ q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q72) _ q90 :); have q99 := (fun (q92 : ¬Tropic.Cmp q5 q49 q34 q35) =>
             have q93 := (Tropic.X.D.small q5 false q34 false q35 q40 (Tropic.X.NF.atom q5 q35) q92 :); have q94 := (Tropic.Step.of_zero q5 q34 true (Tropic.X.D.donePos _ _ _ _ q93 q41) :); have q95 := (Tropic.X.D.negate _ _ _ _ _
             (Tropic.X.D.good q5 true q35 true q34 q40 q41 q94) q81 :); have q96 := (Tropic.X.D.doneNeg _ _ _ _ _ q95 (Tropic.X.NF.atom q5 q35) q79 :); have q97 := (Tropic.Step.prod_sign _ _ _ q77 rfl _ _ q96
             (Classical.byContradiction q76) :); (Tropic.Step.prod_nz q5 q35 q51 q77 (@Eq.refl (NSA.Obj.El q2) q77) q55 q61 (Tropic.Step.sign_zero _ _ q78 q97) :) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q5 q62 4 q34 23 rfl rfl) _ _ (Tropic.spot_intro q5 q62 6 q35 23 rfl rfl) (Classical.byContradiction q99) q86 q65 :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q62 q64 _ q66 2) _
             (Tropic.Mag.times _ _ _ _ q100 2) :); have q160 := (fun (q143 : ¬Tropic.Cmp q5 q49 q35 q51) => have q153 := (Tropic.X.D.small q5 true q35 true q51 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q144)
             (Tropic.X.NF.atom q5 q51) q143 :); have q156 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q153 q152) q151 q155 :); have q157 := (Tropic.X.D.doneNeg _ _ _ _ _ q156 (Tropic.X.NF.atom q5 q35) q79 :);
             have q158 := (Tropic.Step.prod_sign _ _ _ q77 rfl _ _ q157 (Classical.byContradiction q76) :); (Tropic.Step.prod_nz q5 q35 q51 q77 (@Eq.refl (NSA.Obj.El q2) q77) q55 q61 (Tropic.Step.sign_zero _ _ q78 q158) :) :);
             have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q62 6 q35 23 rfl rfl) _ _ (Tropic.spot_intro q5 q62 1 q51 23 rfl rfl) (Classical.byContradiction q160) q55 q65 :); have q162 := (Tropic.Mag.plus _ _ _ _ q142 _
             (Tropic.Mag.times _ _ _ _ q161 2) :); have q163 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q101 _ q162) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q62 0 q52 23 rfl rfl) _ _
             (Tropic.spot_intro q5 q62 3 q7 23 rfl rfl) q53 q58 _ q163 (@Tropic.checked q5 q62 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q164) :) :);
             have q167 := (Tropic.Step.of_zero q5 q35 true (Classical.byContradiction q166) :); have q168 := (Tropic.X.D.good q5 true q34 true q35 q40 (Tropic.X.NF.atom q5 q35) q167 :); have q169 := (Tropic.X.D.doneNeg _ _ _ _ _
             (Tropic.X.D.negate _ _ _ _ _ q168 q81) q41 q79 :); have q170 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q54 q41) q169 :); have q172 := (fun (q48 : Tropic.Cmp q5 q49 q7 q32) => Tropic.Step.cmp_link _ _ _ _ q48
             (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Step.prod_left q5 q34 q34 q32 rfl q170) :); have q173 := (Tropic.X.D.small q5 true q7 true q32 q46 q47 q172 :); have q174 := (Tropic.X.D.plus _ _ _ _ _ _ q31
             (Tropic.X.D.negate _ _ _ _ _ q173 q131) q134 :); have q175 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q174 q129 q138) (Tropic.X.NF.atom q5 q7) q119 :);
             (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _)) q175 :)
           exact Classical.byContradiction q177)
  · rw [stamp_miss e _ _ k]; (set_option backward.isDefEq.respectTransparency false in
                              let q3 := fixed ℝ
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Q 503600000
                              let q7 : (Hy ℝ) := hintCast 0
                              let q8 := |q7|
                              let q9 := Tropic.Op.sub q5 q8 q7
                              let q10 := Tropic.Step.zero q5
                              have q11 := Tropic.Op.aliasEq q5 q7 q10 Cash.NSARules.int_zero
                              have q12 := @Cash.Proof.mzr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))
                              have q13 := Tropic.X.NF.scale q5 q10 q7 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q11 rfl q12
                              let q14 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              let q15 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14
                              have q16 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                              have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q7) (Tropic.X.NF.atom q5 q8) q13 q16
                              have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q20 : (Hy ℝ) := hintCast |0|
                              let q21 : (Hy ℝ) := hintCast (hnatCast cap)
                              have q22 := Tropic.Op.aliasEq q5 q20 q8 (Cash.NSARules.int_abs 0)
                              have q23 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14
                              have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                              have q25 := Tropic.X.NF.scale q5 q8 q20 q15 q15 0 1 0 0 rfl q22 (Tropic.X.NF.atom q5 q8) q24
                              let q26 : (Hy ℝ) := hnatCast (QN 503600000)
                              have q27 := Tropic.Op.aliasEq q5 q21 q26 (Cash.NSARules.int_nat cap)
                              let q28 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q29 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28
                              have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                              let q31 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
                              have q32 := Tropic.X.NF.scale q5 q26 q21 q31 q31 0 1 0 0 (@Eq.refl Bool true) q27 (Tropic.X.NF.atom q5 q26) q30
                              have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q34 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                              have q35 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) q15 q31 (@Cash.Proof.z (NSA.Obj.El q3)
                                (Tropic.X.NF.setup q5)) q15 q33 q34
                              have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q21) q25 q32 q35
                              have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                (⟨1, 0, 0⟩) rfl
                              have q42 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31
                              let q43 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))
                              have q44 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q31 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6
                                (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q31 q41 q42
                              have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q6) (Tropic.X.NF.atom q5 q26) (Tropic.X.NF.atom q5 q6) q44
                              have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q26 q6) (@QN_cast _))
                              have q47 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q15
                              have q48 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43
                              have q49 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q31 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) (@Cash.Proof.z (NSA.Obj.El q3)
                                (Tropic.X.NF.setup q5)) q43 q33 q48
                              have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q49 q47
                              have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q53 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q52 q48
                              have q59 := fun (q57 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q57)
                              let q60 := Tropic.Op.neg q5 q7
                              have q61 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q62 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q7) rfl q13 q61
                              have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q60) (Tropic.X.NF.atom q5 q8) q62 q16
                              have q64 := Tropic.X.D.good _ true q9 false _ _ q63 (Tropic.Op.maxY q5 q7 q60)
                              have q70 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℤ)) _ (|0|) (hnatCast cap))) => have q39 := (fun (q37 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q20 q21)) => q1 (@Iff.mpr _ _
                                (@Tropic.X.Map.weak q5 _ _ _ _) (@Tropic.Step.sign_cover q5 _ q37)) :); have q40 := (Tropic.X.D.good _ _ q6 _ _ _ q36 (Classical.byContradiction q39) :); have q51 := (Tropic.X.D.plus _ _ _ _ _ _ q40
                                (Tropic.X.D.good _ _ q6 _ _ _ q45 q46) q50 :); have q56 := (fun (q2 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q9) => have q19 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q17 q2) q18 :);
                                have q54 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q19 q51 q53) (Tropic.X.NF.atom q5 q6) q41 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _
                                (@Q_large _)) q54 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 :); have q66 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q8 q60) true
                                (Tropic.Op.maxComp q5 q7 q60 q65) :); have q67 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q63 q66) q18 :); have q68 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q64 q17)
                                (Tropic.X.D.doneNeg _ _ _ _ _ q67 q17 q52) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 q68 :)
                              exact Classical.byContradiction q70)

theorem stamp_change_valid (v w : Temp I) :
    Valid (stamp e (changeBy (quant v) (quant w))) := by
  intro b
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp; (set_option backward.isDefEq.respectTransparency false in
           let q2 := fixed ℝ
           let q3 := bucket (ieval v i)
           let q4 := bucket (ieval w i)
           let q5 := q3 - q4
           let q6 := |q5|
           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q8 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
           let q9 := Tropic.Step.zero q8
           let q10 := Q 503600000
           let q11 : (Hy ℝ) := hintCast q5
           let q12 : (Hy ℝ) := hintCast q3
           let q13 : (Hy ℝ) := hintCast q4
           let q14 := q12 - q13
           have q15 := Tropic.Op.aliasEq q8 q11 q14 (Cash.NSARules.int_sub q3 q4)
           let q16 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           have q17 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q18 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           let q19 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q18
           have q20 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q19
           have q21 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q17 q20
           have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q12 q13) (Tropic.X.NF.atom q8 q12) (Tropic.X.NF.atom q8 q13) q21
           have q23 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16
           have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q23 (@Eq.refl Bool true)
           have q25 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q18
           have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
           let q27 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q16
           have q28 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q27 q19
           have q29 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q24 q26 q28
           let q30 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q27 q19
           have q31 := Tropic.X.NF.scale q8 q14 q11 q30 q30 0 1 0 0 (@Eq.refl Bool true) q15 q22 q29
           let q32 := |q11|
           have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q34 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q35 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           let q36 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q35
           have q37 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q36
           have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q34 q37
           have q39 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q38 q33 q37
           have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q32 q11) (Tropic.X.NF.atom q8 q32) q31 q39
           let q42 := Tropic.Op.neg q8 q11
           have q43 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           have q44 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q34 q33 q43
           have q45 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q11) (@Eq.refl (NSA.Obj.El q2) q9) q31 q44
           have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q47 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q17 q37
           have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q47 q46 q37
           have q49 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q32 q42) (Tropic.X.NF.atom q8 q32) q45 q48
           have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q52 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q16
           have q53 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q36 q27 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q35) q52 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
             (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q51 q17 q43
           have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q53 q46 q43
           let q56 : (Hy ℝ) := hintCast q6
           let q57 : (Hy ℝ) := hintCast (hnatCast cap)
           have q58 := Tropic.Op.aliasEq q8 q56 q32 (Cash.NSARules.int_abs q5)
           have q59 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35
           have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
           have q61 := Tropic.X.NF.scale q8 q32 q56 q36 q36 0 1 0 0 (@Eq.refl Bool true) q58 (Tropic.X.NF.atom q8 q32) q60
           let q62 : (Hy ℝ) := hnatCast (QN 503600000)
           have q63 := Tropic.Op.aliasEq q8 q57 q62 (Cash.NSARules.int_nat cap)
           let q64 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q62 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           have q65 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q64
           have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
           let q67 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q64
           have q68 := Tropic.X.NF.scale q8 q62 q57 q67 q67 0 1 0 0 (@Eq.refl Bool true) q63 (Tropic.X.NF.atom q8 q62) q66
           have q69 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q70 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q64
           have q71 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q36 q70 q67 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q36 q69 q37
           have q72 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q56 q57) q61 q68 q71
           have q77 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q78 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q52
           have q79 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q35) q52 q36 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q52 q77 q78
           let q80 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q18
           have q81 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q80 q70
           have q82 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q52 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q80 q70)
           have q83 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q79 q81 q82
           let q84 := |q12|
           let q85 := Tropic.Op.neg q8 q12
           have q86 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q12) rfl (Tropic.X.NF.atom q8 q12) q33
           let q87 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           let q88 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q87
           have q89 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q88
           have q90 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q46 q89
           have q91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q84 q85) (Tropic.X.NF.atom q8 q84) q86 q90
           have q92 := Tropic.X.D.good _ true q10 false _ _ q91 (Tropic.Op.maxY q8 q12 q85)
           let q93 : (Hy ℝ) := hintCast δz * hintCast δz
           let q94 := QN 503500000
           let q95 : (Hy ℝ) := hintCast (hnatCast q94)
           let q96 : (Hy ℝ) := hnatCast q94
           have q97 := Tropic.Op.aliasEq q8 q95 q96 (Cash.NSARules.int_nat q94)
           let q98 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q96 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           have q99 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q98
           have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
           let q101 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q98
           have q102 := Tropic.X.NF.scale q8 q96 q95 q101 q101 0 1 0 0 (@Eq.refl Bool true) q97 (Tropic.X.NF.atom q8 q96) q100
           have q103 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           have q104 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q96 _ _ _ 1 1 q103
           have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
           let q106 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q96 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           let q107 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q106
           have q108 := Tropic.X.NF.mul q8 q95 q95 q93 q101 q101 q107 (@Eq.refl (NSA.Obj.El q2) q93) q102 q102 q105
           let q110 := Tropic.Step.two q8
           have q111 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 503600000 rfl
           let q112 := Q 503500000
           let q113 := Tropic.Step.one q8
           have q114 := @Iff.mp _ (¬Tropic.Cmp q8 q112 q10 q113) (@Iff.refl _) (Q_gap q111)
           have q115 := Tropic.X.D.good q8 true q95 false q96 q101 (Tropic.X.NF.atom q8 q96) (Cash.NSARules.nat_nonneg q94)
           have q119 := fun (q117 : Tropic.Good q8 false false q113) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q117)
           have q122 := fun (q120 : Tropic.Good q8 false false q112) => @Iff.mp (0 < q112) (¬Tropic.Good q8 true true q112) (Tropic.Op.ltNot q8 q9 q112) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q112 true q120)
           let q123 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q113) (Tropic.fork q8 1 (fun h => q112) fun h => Tropic.Step.cost q8 q112)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q10)
             fun h => q95) (Tropic.fork q8 5 (fun h => q93) fun h => q96)) }
           have q124 := Tropic.spot_intro q8 q123 2 (Tropic.Step.cost q8 q112) 23 rfl rfl
           let q125 := Tropic.Mag.join q8 q110 q112
           have q126 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q125)
           have q127 := Tropic.Mag.weak _ _ _ q110 _ _ (Tropic.spot_intro q8 q123 1 q112 23 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q8 q112) q122 q126
           have q128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q112 _ (@Tropic.spot_intro q8 _ 2 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 _ q110 q112 (@Tropic.Mag.rootMark q8 _))) _ q127
           have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q113 23 rfl rfl))) _ q128
           have q130 := @Iff.mp _ (¬Tropic.Cmp q8 q110 q112 q113) (@Iff.refl _) (@And.right _ _ (@Q_large _))
           have q131 := Tropic.checked q8 q123 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
           have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q123 0 q113 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 1 q112 23 rfl rfl) q130 q119 _ q129 q131
           have q133 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q123 0 q113 23 rfl rfl)
           have q137 := fun (q135 : ¬Tropic.Good q8 true false q112) => @Iff.mp (0 < q112) (¬Tropic.Good q8 true true q112) (Tropic.Op.ltNot q8 q9 q112) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q135)
           let q138 := Tropic.Op.mul q8 q96 q112
           have q139 := Tropic.Step.prod_sign q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) false false (Cash.NSARules.nat_nonneg q94) (Classical.byContradiction q137)
           have q140 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q142 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q149 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q125)
           have q150 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q124 q149) 2
           have q165 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q106
           have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q165 (@Eq.refl Bool true)
           let q167 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q106
           let q169 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q19 q88
           have q170 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q169 q167
           let q171 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q169
           have q173 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q52 q167
           have q174 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q70 q88
           let q175 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q70 q88
           have q176 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q175
           have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q33 q174 q176
           have q178 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q52) q175
           have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q173 q177 q178
           let q181 : (Hy ℝ) := hintCast |q3|
           let q182 : (Hy ℝ) := hintCast (δz * δz)
           have q183 := Tropic.Op.aliasEq q8 q181 q84 (Cash.NSARules.int_abs q3)
           have q184 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87
           have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 (@Eq.refl Bool true)
           have q186 := Tropic.X.NF.scale q8 q84 q181 q88 q88 0 1 0 0 (@Eq.refl Bool true) q183 (Tropic.X.NF.atom q8 q84) q185
           have q187 := Tropic.Op.aliasEq q8 q182 q93 (Cash.NSARules.int_mul δz δz)
           have q188 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
           have q189 := Tropic.X.NF.scale q8 q93 q182 q107 q107 0 1 0 0 (@Eq.refl Bool true) q187 q108 q188
           have q190 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q191 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q106) q88 q107 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q88 q190 q89
           have q192 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q181 q182) q186 q189 q191
           have q193 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|q3|) (δz * δz)
           have q194 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q181 q182)) q193 (bucket_bound (ieval v i))
           have q195 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q196 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q87
           have q197 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q106) q88 q107 q196 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
             (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q190 q195 q43
           have q198 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q192 q194) q197
           let q199 := |q13|
           let q200 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q199 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           let q201 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q200
           have q202 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q201
           have q203 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q17 q202
           have q204 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q199 q13) (Tropic.X.NF.atom q8 q199) (Tropic.X.NF.atom q8 q13) q203
           let q205 := Tropic.Op.neg q8 q13
           have q206 := Tropic.X.D.good _ true q10 false _ _ q204 (Tropic.Op.maxX q8 q13 q205)
           have q207 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q107 q27
           have q208 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q196 q201
           let q209 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q201 q196
           have q210 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q107 q27) q209
           have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q207 q208 q210
           let q212 : (Hy ℝ) := hintCast |q4|
           have q213 := Tropic.Op.aliasEq q8 q212 q199 (Cash.NSARules.int_abs q4)
           have q214 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q200
           have q215 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q214 (@Eq.refl Bool true)
           have q216 := Tropic.X.NF.scale q8 q199 q212 q201 q201 0 1 0 0 (@Eq.refl Bool true) q213 (Tropic.X.NF.atom q8 q199) q215
           have q217 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q190 q202
           have q218 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q212 q182) q216 q189 q217
           have q219 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|q4|) (δz * δz)
           have q220 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q212 q182)) q219 (bucket_bound (ieval w i))
           have q221 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q222 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q200
           have q223 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q106) q201 q107 q222 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
             (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q190 q221 q43
           have q224 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q218 q220) q223
           have q225 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q226 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q67
           let q227 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)))
           have q228 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227 q67 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q10 (nat_lit 1)
             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q67 q225 q226
           have q229 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q62 q10) (Tropic.X.NF.atom q8 q62) (Tropic.X.NF.atom q8 q10) q228
           have q230 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q62 q10) (@QN_cast _))
           have q231 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q222 q67
           let q232 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q222 q67
           have q233 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227 q232
           have q234 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q231 q233
           have q235 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q107 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227 q232)
           have q236 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q234 q235
           have q237 := Tropic.X.D.plus _ _ _ _ _ _ q224 (Tropic.X.D.good _ _ q10 _ _ _ q229 q230) q236
           have q238 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q106 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
           let q239 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q106
           have q240 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q27
           have q241 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q238 q240
           have q242 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q196 q67
           let q243 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q67 q196
           have q244 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q243
           have q245 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q221 q242 q244
           have q246 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227 q243
           have q247 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q245 q246
           let q248 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227 q243
           have q249 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q27) q248
           have q250 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q241 q247 q249
           have q251 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q198 q206 q211) q237 q250
           have q252 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q106 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
           have q253 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q52 q239 q27 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2)
             (Tropic.X.NF.setup q8)) q252 q34 q43
           have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q69 q195 q43
           have q255 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227
           have q256 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227 q243 q175 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q227 q254 q255
           have q257 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q227
           have q258 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q52) q175 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q27) q248 (@Cash.Proof.z
             (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q227 q227 q253 q256 q257
           let q264 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q112 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
           have q265 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q266 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q101
           have q267 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q265 q266
           have q268 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q96 q112) (Tropic.X.NF.atom q8 q96) (Tropic.X.NF.atom q8 q112) q267
           have q269 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q96 q112) (@QN_cast _))
           have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q142 q265 q43
           have q271 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q96 _ _ _ q268 q269) q270
           have q272 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q264 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q274 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q98)
           have q275 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q265 q274
           have q300 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q51 q34 q43
           have q301 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q300 q33 q43
           have q303 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q19 q70
           have q304 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q27
           have q305 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q35) q27 q36 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q27 q77 q304
           have q306 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q27 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q19 q70)
           have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q305 q303 q306
           have q311 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q96 q112) (@QN_cast _))
           have q313 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q264)
           have q314 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q140 q313
           have q318 := fun (q310 : ¬Tropic.Cmp q8 q110 q112 q96) => have q312 := (Tropic.X.D.small q8 true q112 true q96 q101 (Tropic.X.NF.atom q8 q96) q310 :); have q315 := (Tropic.X.D.plus _ _ _ _ _ _
             (Tropic.X.D.negate _ _ _ _ _ q312 q142) (Tropic.X.D.good _ _ q112 _ _ _ q268 q311) q314 :); have q316 := (Tropic.X.D.doneNeg _ _ _ _ _ q315 (Tropic.X.NF.atom q8 q112) q265 :);
             (@Iff.mp (0 < q112) (¬Tropic.Good q8 true true q112) (Tropic.Op.ltNot q8 q9 q112) (@And.left _ _ (@Q_large _)) q316 :)
           have q319 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318) q122
           have q323 := fun (q309 : Tropic.Good q8 false false q95) => have q320 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q8 _ q96 q101 _ (@Tropic.X.D.good q8 _ q96 _ q95 q101 q102 (@Tropic.Step.of_zero q8 q95 _ q309)) q142)
             (Tropic.X.NF.atom q8 q96) q140 :); have q321 := (Tropic.Step.prod_sign _ _ _ q138 rfl _ _ q320 (Classical.byContradiction q137) :);
             (Tropic.Step.prod_nz q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) q319 q122 (Tropic.Step.sign_zero _ _ q139 q321) :)
           have q324 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q123 4 q95 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 4 q95 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 5 q93 23 rfl rfl) rfl
             (Tropic.Step.prod_nz q8 q95 q95 q93 rfl q323 q323)
           have q325 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q125 _ q324) _ q150
           have q326 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q125 _ q133) _ q325
           have q334 := fun (q327 : ¬Tropic.Cmp q8 q110 q95 q96) => have q328 := (Tropic.X.D.small q8 false q95 false q96 q101 (Tropic.X.NF.atom q8 q96) q327 :); have q329 := (Tropic.Step.of_zero q8 q95 true
             (Tropic.X.D.donePos _ _ _ _ q328 q102) :); have q330 := (Tropic.X.D.good q8 true q96 true q95 q101 q102 q329 :); have q331 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q330 q142)
             (Tropic.X.NF.atom q8 q96) q140 :); have q332 := (Tropic.Step.prod_sign _ _ _ q138 rfl _ _ q331 (Classical.byContradiction q137) :);
             (Tropic.Step.prod_nz q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) q319 q122 (Tropic.Step.sign_zero _ _ q139 q332) :)
           have q335 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q123 4 q95 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 6 q96 23 rfl rfl) (Classical.byContradiction q334) q323 q126
           have q336 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q123 q125 _ q127 2) _ (Tropic.Mag.times _ _ _ _ q335 2)
           have q342 := fun (q338 : ¬Tropic.Cmp q8 q110 q96 q112) => have q339 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q8 _ q96 _ _ _ (@Tropic.X.D.negate q8 _ q96 _ _ (@Tropic.X.D.small q8 _ q96 _ q112 _
             (Tropic.X.NF.atom q8 q112) q338) q272) q271 q275) (Tropic.X.NF.atom q8 q96) q140 :); have q340 := (Tropic.Step.prod_sign _ _ _ q138 rfl _ _ q339 (Classical.byContradiction q137) :);
             (Tropic.Step.prod_nz q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) q319 q122 (Tropic.Step.sign_zero _ _ q139 q340) :)
           have q343 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q123 6 q96 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 1 q112 23 rfl rfl) (Classical.byContradiction q342) q319 q126
           have q348 := fun (q308 : Tropic.Cmp q8 q110 q10 q93) => have q337 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q123 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 5 q93 23 rfl rfl) q308
             (Tropic.Step.cmp_z _ _ _ _ q114) q126 :); have q344 := (Tropic.Mag.plus _ _ _ _ q337 _ (Tropic.Mag.times _ _ _ _ q343 2) :); have q345 := (Tropic.Mag.plus _ _ _ _ q326 _ (Tropic.Mag.plus _ _ _ _ q336 _ q344) :);
             have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q123 0 q113 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 3 q10 23 rfl rfl) q114 q119 _ q345 (@Tropic.checked q8 q123 _ 23 rfl (@Eq.refl Bool true)) :);
             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q346) :)
           have q349 := Tropic.X.D.small q8 true q10 true q93 q107 q108 q348
           have q350 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q33 q89
           let q351 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q80 q88
           have q352 := Tropic.X.NF.sub q8 q84 q12 (Tropic.Op.sub q8 q84 q12) q88 q19 q351 (Tropic.Op.subRow q8 q84 q12) (Tropic.X.NF.atom q8 q84) (Tropic.X.NF.atom q8 q12) q350
           have q353 := Tropic.X.D.good _ true q10 false _ _ q352 (Tropic.Op.maxX q8 q12 q85)
           have q354 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q351 q167
           have q355 := Tropic.X.D.plus q8 true q10 q351 q167 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q351) q353 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q349 q166) q354
           have q356 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q27 q167
           have q357 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q46 q174 q176
           have q358 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q27) q175
           have q359 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q356 q357 q358
           have q361 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q13) rfl (Tropic.X.NF.atom q8 q13) q17
           have q362 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q34 q202
           have q363 := Tropic.X.NF.sub q8 q199 q205 (Tropic.Op.sub q8 q199 q205) q201 q27 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q52 q201) (Tropic.Op.subRow q8 q199 q205) (Tropic.X.NF.atom q8 q199) q361 q362
           have q364 := Tropic.X.D.good _ true q10 false _ _ q363 (Tropic.Op.maxY q8 q13 q205)
           have q365 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q107 q52
           have q366 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q107 q52) q209
           have q367 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q365 q208 q366
           have q368 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q52
           have q369 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q107 q52 q107 q239 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q52) q238 q368
           have q370 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q52) q248
           have q371 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q369 q247 q370
           have q372 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q198 q364 q367) q237 q371
           have q373 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q252 q17 q43
           have q374 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q27) q175 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q239 q52) q248 (@Cash.Proof.z
             (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q227 q227 q373 q256 q257
           have q377 := fun (q1 : ¬q6 ≤ hnatCast cap) => have q75 := (fun (q73 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q56 q57)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q8 _ _ q6 _) (@Tropic.Step.sign_cover q8 _ q73)) :);
             have q76 := (Tropic.X.D.good _ _ q10 _ _ _ q72 (Classical.byContradiction q75) :); have q298 := (fun (q41 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q32 q11)) => have q50 := (Tropic.Step.of_zero _
             (Tropic.Op.sub q8 q32 q42) true (Tropic.Op.maxComp q8 q11 q42 q41) :); have q55 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q49 q50) q54 :); have q261 := (fun (q163 : ¬Tropic.Cmp q8 q110 q10 q93) =>
             have q164 := (Tropic.X.D.small q8 true q10 true q93 q107 q108 q163 :); have q168 := (Tropic.X.D.scale q8 true q10 true 2 0 q107 q167 q164 q166 :); have q172 := (Tropic.X.D.plus q8 true q10 q169 q167 q171 q92 q168 q170 :);
             have q180 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q55 q76 q83) q172 q179 :); have q259 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q180 q251 q258) (Tropic.X.NF.atom q8 q10) q225 :);
             (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q9 q10) (@And.left _ _ (@Q_large _)) q259 :) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q123 3 q10 23 rfl rfl) _ _
             (Tropic.spot_intro q8 q123 5 q93 23 rfl rfl) (Classical.byContradiction q261) (Tropic.Step.cmp_z _ _ _ _ q114) q126 :); have q286 := (fun (q116 : ¬Tropic.Good q8 false false q96) => have q147 := (fun
             (q134 : Tropic.Good q8 false false q95) => have q141 := (Tropic.X.D.good q8 true q96 true q95 q101 q102 (Tropic.Step.of_zero q8 q95 true q134) :); have q143 := (Tropic.X.D.negate q8 true q96 q101 (@Cash.Proof.leaf
             (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q98) q141 q142 :); have q144 := (Tropic.X.D.doneNeg _ _ _ _ _ q143 (Tropic.X.NF.atom q8 q96) q140 :); have q145 := (Tropic.Step.prod_sign _ _ _ q138 rfl _ _ q144
             (Classical.byContradiction q137) :); (Tropic.Step.prod_nz q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) q116 q122 (Tropic.Step.sign_zero _ _ q139 q145) :) :); have q148 := (Tropic.Mag.ofMul _ _ _ _
             (Tropic.spot_intro q8 q123 4 q95 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 4 q95 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 5 q93 23 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q93)
             (Tropic.Step.prod_nz q8 q95 q95 q93 rfl q147 q147) :); have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q125 _ q148) _ q150 :); have q152 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q125 _ q133) _ q151 :);
             have q160 := (fun (q153 : ¬Tropic.Cmp q8 q110 q95 q96) => have q154 := (Tropic.X.D.small q8 false q95 false q96 q101 (Tropic.X.NF.atom q8 q96) q153 :); have q155 := (Tropic.Step.of_zero q8 q95 true
             (Tropic.X.D.donePos _ _ _ _ q154 q102) :); have q156 := (Tropic.X.D.good q8 true q96 true q95 q101 q102 q155 :); have q157 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q156 q142)
             (Tropic.X.NF.atom q8 q96) q140 :); have q158 := (Tropic.Step.prod_sign _ _ _ q138 rfl _ _ q157 (Classical.byContradiction q137) :); (Tropic.Step.prod_nz q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) q116 q122
             (Tropic.Step.sign_zero _ _ q139 q158) :) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q123 4 q95 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 6 q96 23 rfl rfl) (Classical.byContradiction q160) q147 q126 :);
             have q162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q123 q125 _ q127 2) _ (Tropic.Mag.times _ _ _ _ q161 2) :); have q280 := (fun (q263 : ¬Tropic.Cmp q8 q110 q96 q112) =>
             have q273 := (Tropic.X.D.small q8 true q96 true q112 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q264) (Tropic.X.NF.atom q8 q112) q263 :); have q276 := (Tropic.X.D.plus _ _ _ _ _ _
             (Tropic.X.D.negate _ _ _ _ _ q273 q272) q271 q275 :); have q277 := (Tropic.X.D.doneNeg _ _ _ _ _ q276 (Tropic.X.NF.atom q8 q96) q140 :); have q278 := (Tropic.Step.prod_sign _ _ _ q138 rfl _ _ q277
             (Classical.byContradiction q137) :); (Tropic.Step.prod_nz q8 q96 q112 q138 (@Eq.refl (NSA.Obj.El q2) q138) q116 q122 (Tropic.Step.sign_zero _ _ q139 q278) :) :); have q281 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q8 q123 6 q96 23 rfl rfl) _ _ (Tropic.spot_intro q8 q123 1 q112 23 rfl rfl) (Classical.byContradiction q280) q116 q126 :); have q282 := (Tropic.Mag.plus _ _ _ _ q262 _ (Tropic.Mag.times _ _ _ _ q281 2) :);
             have q283 := (Tropic.Mag.plus _ _ _ _ q152 _ (Tropic.Mag.plus _ _ _ _ q162 _ q282) :); have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q123 0 q113 23 rfl rfl) _ _
             (Tropic.spot_intro q8 q123 3 q10 23 rfl rfl) q114 q119 _ q283 (@Tropic.checked q8 q123 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q284) :) :);
             have q287 := (Tropic.Step.of_zero q8 q96 true (Classical.byContradiction q286) :); have q288 := (Tropic.X.D.good q8 true q95 true q96 q101 (Tropic.X.NF.atom q8 q96) q287 :); have q289 := (Tropic.X.D.doneNeg _ _ _ _ _
             (Tropic.X.D.negate _ _ _ _ _ q288 q142) q102 q140 :); have q290 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q115 q102) q289 :); have q292 := (fun (q109 : Tropic.Cmp q8 q110 q10 q93) =>
             Tropic.Step.cmp_link _ _ _ _ q109 (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Step.prod_left q8 q95 q95 q93 rfl q290) :); have q293 := (Tropic.X.D.small q8 true q10 true q93 q107 q108 q292 :);
             have q294 := (Tropic.X.D.plus q8 true q10 q169 q167 q171 q92 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q293 q166) q170 :); have q295 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q55 q76 q83) q294 q179 :);
             have q296 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q295 q251 q258) (Tropic.X.NF.atom q8 q10) q225 :); (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q9 q10) (@And.left _ _
             (@Q_large _)) q296 :) :); have q299 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q298) :); have q302 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q40 q299) q301 :);
             have q360 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q302 q76 q307) q355 q359 :); have q375 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q360 q372 q374) (Tropic.X.NF.atom q8 q10) q225 :);
             (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q9 q10) (@And.left _ _ (@Q_large _)) q375 :)
           exact Classical.byContradiction q377)
  · rw [stamp_miss e _ _ k]; (set_option backward.isDefEq.respectTransparency false in
                              let q3 := fixed ℝ
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Q 503600000
                              let q7 : (Hy ℝ) := hintCast 0
                              let q8 := |q7|
                              let q9 := Tropic.Op.sub q5 q8 q7
                              let q10 := Tropic.Step.zero q5
                              have q11 := Tropic.Op.aliasEq q5 q7 q10 Cash.NSARules.int_zero
                              have q12 := @Cash.Proof.mzr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))
                              have q13 := Tropic.X.NF.scale q5 q10 q7 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q11 rfl q12
                              let q14 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              let q15 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14
                              have q16 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                              have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q7) (Tropic.X.NF.atom q5 q8) q13 q16
                              have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q20 : (Hy ℝ) := hintCast |0|
                              let q21 : (Hy ℝ) := hintCast (hnatCast cap)
                              have q22 := Tropic.Op.aliasEq q5 q20 q8 (Cash.NSARules.int_abs 0)
                              have q23 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14
                              have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                              have q25 := Tropic.X.NF.scale q5 q8 q20 q15 q15 0 1 0 0 rfl q22 (Tropic.X.NF.atom q5 q8) q24
                              let q26 : (Hy ℝ) := hnatCast (QN 503600000)
                              have q27 := Tropic.Op.aliasEq q5 q21 q26 (Cash.NSARules.int_nat cap)
                              let q28 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q29 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28
                              have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                              let q31 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
                              have q32 := Tropic.X.NF.scale q5 q26 q21 q31 q31 0 1 0 0 (@Eq.refl Bool true) q27 (Tropic.X.NF.atom q5 q26) q30
                              have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q34 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                              have q35 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) q15 q31 (@Cash.Proof.z (NSA.Obj.El q3)
                                (Tropic.X.NF.setup q5)) q15 q33 q34
                              have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q21) q25 q32 q35
                              have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                (⟨1, 0, 0⟩) rfl
                              have q42 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31
                              let q43 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))
                              have q44 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q31 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6
                                (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q31 q41 q42
                              have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q6) (Tropic.X.NF.atom q5 q26) (Tropic.X.NF.atom q5 q6) q44
                              have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q26 q6) (@QN_cast _))
                              have q47 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q15
                              have q48 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43
                              have q49 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q31 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) (@Cash.Proof.z (NSA.Obj.El q3)
                                (Tropic.X.NF.setup q5)) q43 q33 q48
                              have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q49 q47
                              have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q53 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q52 q48
                              have q59 := fun (q57 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q57)
                              let q60 := Tropic.Op.neg q5 q7
                              have q61 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                              have q62 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q7) rfl q13 q61
                              have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q60) (Tropic.X.NF.atom q5 q8) q62 q16
                              have q64 := Tropic.X.D.good _ true q9 false _ _ q63 (Tropic.Op.maxY q5 q7 q60)
                              have q70 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℤ)) _ (|0|) (hnatCast cap))) => have q39 := (fun (q37 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q20 q21)) => q1 (@Iff.mpr _ _
                                (@Tropic.X.Map.weak q5 _ _ _ _) (@Tropic.Step.sign_cover q5 _ q37)) :); have q40 := (Tropic.X.D.good _ _ q6 _ _ _ q36 (Classical.byContradiction q39) :); have q51 := (Tropic.X.D.plus _ _ _ _ _ _ q40
                                (Tropic.X.D.good _ _ q6 _ _ _ q45 q46) q50 :); have q56 := (fun (q2 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q9) => have q19 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q17 q2) q18 :);
                                have q54 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q19 q51 q53) (Tropic.X.NF.atom q5 q6) q41 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _
                                (@Q_large _)) q54 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 :); have q66 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q8 q60) true
                                (Tropic.Op.maxComp q5 q7 q60 q65) :); have q67 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q63 q66) q18 :); have q68 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q64 q17)
                                (Tropic.X.D.doneNeg _ _ _ _ _ q67 q17 q52) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 q68 :)
                              exact Classical.byContradiction q70)

theorem stamp_change (v w : IV I) (b) :
    stamp e v b = stamp e w b + stamp e (changeBy v w) b := by
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp
  · simp [stamp_miss e _ _ k]

theorem tempZero_apply (i : I) : tempZero I i = 0 := by (suffices q0 : ∀ {I : Type} (i : I), (fun (x : I) => OfNat.ofNat (α := ℝ) (nat_lit 0)) i = OfNat.ofNat (nat_lit 0) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1)
                                                              (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
                                                              (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (tempZero._proof_1 I) _ q7 :);
                                                              have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :);
                                                              have q10 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                              (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℝ)) (tempZero I) (fun i =>
                                                              ⟨⟨PUnit.unit, q2 (q4.run i)⟩, ℝ⟩) (fun i x => 0) q9 q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q5 q10 q6 :);
                                                              have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) (tempZero I) i) _ q11 :); have q13 := (Transfer.tr_eq _ _ (ieval (tempZero I) i) _ _ _ q12
                                                              (@Transfer.tr_std q4.stage ℝ 0) :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14)) (q5 q14) :); (Transfer.doneBase q4.stage _
                                                              (Transfer.finish _ _ q13 q15) :) :); (Transfer.discharge _ _ _ _ _ q3 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                                            exact Transfer.doneClose _ _ q20); clear I tempZero_apply i; intro I i); rfl

theorem stamp_zero (b) : stamp e (quant (tempZero I)) b = 0 := by
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp [tempZero_apply]
  · rw [stamp_miss e _ _ k]

theorem stamp_moves (p : HPerm I) (v : Temp I) (b) :
    stamp e (quant (spin p v)) (bankSpin e p b) = stamp e (quant v) b := by
  apply stamp_spin
  intro i; rw [quant_apply,quant_apply,
    show spin p v (p i) = v i by (suffices q0 : ∀ {I : Type} (v : I → ℝ) (p : I ≃ I) (i : I), (fun i => v (DFunLike.coe (Equiv.symm p) i)) (DFunLike.coe p i) = v i from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q19 := @ieval._proof_1 I (fixed ℝ) (spin p v) (HEquiv.eval p i)
                                     have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4
                                       (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q42 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ)
                                       (q9 : Rep q7.stage v q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                       (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :);
                                       have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q41 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) ≃ q2 (q7.run (q13.run i)))
                                       (q15 : Rep q13.stage p q14) => have q39 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q16.run i)))) (q18 : Rep q16.stage i q17) =>
                                       have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                                       (Rep.reidx q3 q7) q13) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Temp I) _ v _ (fun i => q8 (q13.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q9 q13) q16) :);
                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ p _ (fun i => q14 (q16.run i)) q21 (Rep.reidx q15 q16) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@spin._proof_1 I p v) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q20 (@Transfer.tr_std q16.stage Type ℝ) :);
                                       have q25 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℝ)) (spin p v) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run
                                       (q16.run i)))⟩, ℝ⟩) (fun i i_1 => q8 (q13.run (q16.run i)) (DFunLike.coe (Equiv.symm (q14 (q16.run i))) i_1)) q24 q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run (q16.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
                                       (HEquiv I I) _ p _ (fun i => q14 (q16.run i)) q26 (Rep.reidx q15 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q17 q27 q18 :);
                                       have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I p i) _ q28 :); have q30 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
                                       (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℝ)) (spin p v)) (HEquiv.eval p i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run
                                       (q13.run (q16.run i)))⟩, ℝ⟩, fun i_1 => q8 (q13.run (q16.run i)) (DFunLike.coe (Equiv.symm (q14 (q16.run i))) i_1)⟩) (fun i => DFunLike.coe (q14 (q16.run i)) (q17 i)) q25 q29 :);
                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ v _ (fun i => q8 (q13.run (q16.run i))) q24 (Rep.reidx (Rep.reidx q9 q13) q16) :);
                                       have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q17 q31 q18 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) v i) _ q32 :);
                                       have q34 := (Transfer.tr_eq _ _ (ieval (spin p v) (HEquiv.eval p i)) (ieval v i) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q30) q33 :); have q37 := (fun (q35 : ShelfModel.Sample) => @q0 (q2 (q7.run
                                       (q13.run (q16.run q35)))) (q8 (q13.run (q16.run q35))) (q14 (q16.run q35)) (q17 q35) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q34 q37) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                       (Rep.reidx q3 q7) q13) q39 :) :); (Transfer.discharge _ _ (HPerm I) _ _ q12 q41 :) :); (Transfer.discharge _ _ (Temp I) _ _ q6 q42 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :)
                                     exact Transfer.doneClose _ _ q45); clear I e stamp_moves p v i; intro I v p i); simp]

end OAI.NumberTheory.RankCircuits.XTR.Player
