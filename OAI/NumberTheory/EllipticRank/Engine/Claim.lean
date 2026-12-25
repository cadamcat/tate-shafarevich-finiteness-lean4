-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Rewrite
public import OAI.NumberTheory.EllipticRank.Engine.Splice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth Classical
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}

def see (r : Sensor a) (d : ℝˢ) (x : Expr a) : Claim s := Transfer.Prog.read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) × (delta% (delta% ρ.1).2).Sensor (delta% ρ.2)) × ℝ) × Alphabet.Expr
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Alphabet.Claim (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun ρ =>
  { target := (delta% (delta% (delta% (delta% ρ.1).1).1).2), sensor := (delta% (delta% (delta% ρ.1).1).2), offset := (delta% (delta% ρ.1).2), expr := (delta% ρ.2) }) (Transfer.Prog.push
  ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) × (delta% (delta% ρ.1).2).Sensor (delta% ρ.2)) × ℝ) (fun ρ => Alphabet.Expr (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (exprs a)
  (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) × (delta% (delta% ρ.1).2).Sensor (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × (delta% ρ.2).Target) (fun ρ =>
  (delta% (delta% ρ.1).2).Sensor (delta% ρ.2)) (sensors a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => (delta% ρ.2).Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
  (fixed Alphabet) Transfer.Prog.empty s) a) r) d) x) (claims s) (by
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q32 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Target) (q6 : Rep q4.stage a q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                                 (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
                                                                 (targets s) _ a _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q8 :); have q31 := (fun (q10 : Reidx q4.stage)
                                                                 (q11 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run i))).Sensor (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                 (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                                                 have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5 (q10.run i)) q15 (Rep.reidx q6 q10) :); have q17 := (Transfer.Prog.rep_readType _
                                                                 (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q16 :); have q29 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q10.stage d q13) => have q28 := (fun (q18 : Reidx q10.stage)
                                                                 (q19 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q4.run (q10.run (q18.run i)))) (q5 (q10.run (q18.run i)))) (q20 : Rep q18.stage x q19) =>
                                                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage)
                                                                 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5 (q10.run (q18.run i))) q21
                                                                 (Rep.reidx (Rep.reidx q6 q10) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q11 (q18.run i)) q22
                                                                 (Rep.reidx q12 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q13 (q18.run i)) q23 (Rep.reidx q14 q18) :);
                                                                 have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ q19 q24 q20 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                 Alphabet.Claim ρ.2) _ _ q21 :); have q27 := (@Transfer.Prog.fits q18.stage
                                                                 ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
                                                                 { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push
                                                                 ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) (Transfer.Prog.push
                                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
                                                                 ρ.1.2.Sensor ρ.2) (sensors a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                 (fixed Alphabet) Transfer.Prog.empty s) a) r) d) x) (claims s) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩, q5 (q10.run (q18.run i))⟩, q11 (q18.run i)⟩, q13
                                                                 (q18.run i)⟩, q19 i⟩) q25 q26 :); (Transfer.doneBase q18.stage _ q27 :) :); (Transfer.discharge _ _ (exprs a) _ _ q17 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q10.stage Type ℝ) q29 :) :); (Transfer.discharge _ _ (sensors a) _ _ q9 q31 :) :); (Transfer.discharge _ _ (targets s) _ _
                                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q34 :)
                                                               exact Transfer.doneClose _ _ q36))

namespace Claim

variable (c : Claim s)

def target : Target s := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2).Target) (fun ρ => (delta% ρ.2).target) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
  Alphabet.Claim (delta% ρ.2)) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (targets s) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Claim (q2
                                (q4.run i))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q7 :);
                                have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                Alphabet.Claim ρ.2) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (targets s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q13 :)
                              exact Transfer.doneClose _ _ q15))
def sensor : Sensor c.target := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2).Sensor (delta% ρ.2).target) (fun ρ => (delta% ρ.2).sensor) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim (delta% ρ.2)) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (sensors (target c)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Alphabet) (q10 : Rep q8 s q9) => have q18 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Alphabet.Claim
                                       (q9 (q11.run i))) (q13 : Rep q11.stage c q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
                                       (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ c _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.2.Target) _ _ q14 :); have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.push
                                       ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (targets s) (fun i => ⟨⟨PUnit.unit, q9
                                       (q11.run i)⟩, q12 i⟩) q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8
                                       (PUnit.{1}) _ _ _ s _ q9 (@Transfer.Prog.models_empty q8) q10)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Alphabet) q20 :)
                                     have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Claim (q2
                                       (q4.run i))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                       (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ c _ q5 q7 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                       (fixed Alphabet) Transfer.Prog.empty s) (target c) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).target) q7 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2.Sensor ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Sensor ρ.2.target) (fun ρ => ρ.2.sensor)
                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (sensors
                                       (target c)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q23 q26 :); (Transfer.doneBase q4.stage _ q27 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q30 :)
                                     exact Transfer.doneClose _ _ q32))
def offset : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).offset) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim (delta% ρ.2))
  (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (fixed ℝ) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q4.run i)))
                          (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                          have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.offset) _ (fixed ℝ) _ q8
                          (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                          (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q12 :)
                        exact Transfer.doneClose _ _ q14))
def expr : Expr c.target := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim (delta% ρ.2)) (fun ρ => Alphabet.Expr (delta% (delta% ρ.1).2) (delta% ρ.2).target) (fun ρ => (delta% ρ.2).expr) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim (delta% ρ.2)) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (exprs (target c)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Alphabet) (q10 : Rep q8 s q9) => have q18 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Alphabet.Claim (q9
                                   (q11.run i))) (q13 : Rep q11.stage c q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
                                   (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ c _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q14 :);
                                   have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                   Alphabet.Claim ρ.2) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (targets s) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :);
                                   (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ s _ q9
                                   (@Transfer.Prog.models_empty q8) q10)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Alphabet) q20 :)
                                 have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Claim (q2
                                   (q4.run i))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                   (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ c _ q5 q7 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                   (fixed Alphabet) Transfer.Prog.empty s) (target c) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).target) q7 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                   Alphabet.Expr ρ.1.2 ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2.target) (fun ρ => ρ.2.expr)
                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) (claims s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) c) (exprs (target c))
                                   (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q23 q26 :); (Transfer.doneBase q4.stage _ q27 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q30 :)
                                 exact Transfer.doneClose _ _ q32))

theorem eta : see c.sensor c.offset c.expr = c := by (suffices q0 : ∀ {x3 : Alphabet}, ∀ (x4 : Alphabet.Claim x3), @Eq (Alphabet.Claim x3) (@Alphabet.Claim.mk x3 x4.target x4.sensor x4.offset x4.expr) x4 from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q4 := fixed Alphabet
                                                         let q8 := claims s
                                                         let q15 := targets s
                                                         let q16 := target c
                                                         let q23 := sensors q16
                                                         let q32 := exprs q16
                                                         let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s
                                                         let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q15 q40 q16
                                                         let q42 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                           ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q23 q41 (sensor c)) (offset c)
                                                         have q52 := fun (q9 : ShelfModel.Stage) => have q50 := (fun (q10 : ShelfModel.Sample → Alphabet) (q11 : Rep q9 s q10) => have q48 := (fun (q12 : Reidx q9)
                                                           (q13 : (i : ShelfModel.Sample) → (q10 (q12.run i)).Target) (q14 : Rep q12.stage q16 q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q10
                                                           (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q15 _ q16 _ q13 q17 q14 :);
                                                           have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q18 :); have q47 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → (q10 (q12.run
                                                           (q20.run i))).Sensor (q13 (q20.run i))) (q22 : Rep q20.stage (sensor c) q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q10 (q12.run
                                                           (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q11 q12) q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q15 _ q16 _ (fun i =>
                                                           q13 (q20.run i)) q26 (Rep.reidx q14 q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q27 :); have q45 := (fun (q24 : ShelfModel.Sample → ℝ)
                                                           (q25 : Rep q20.stage (offset c) q24) => have q44 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Alphabet.Expr (q10 (q12.run (q20.run (q29.run i)))) (q13 (q20.run
                                                           (q29.run i)))) (q31 : Rep q29.stage (expr c) q30) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q12) q20) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ (fun i => q10 (q12.run (q20.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           ρ.2.Target) q15 _ q16 _ (fun i => q13 (q20.run (q29.run i))) q34 (Rep.reidx (Rep.reidx q14 q20) q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q23 _
                                                           (sensor c) _ (fun i => q21 (q29.run i)) q35 (Rep.reidx q22 q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (offset c) _ (fun i => q24 (q29.run i)) q36
                                                           (Rep.reidx q25 q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q32 _ (expr c) _ q30 q37 q31 :);
                                                           have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q34 :); have q43 := (@Transfer.Prog.fits q29.stage
                                                           ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
                                                           { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ)
                                                           (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q32 q42 (expr c)) q8 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q10 (q12.run (q20.run (q29.run i)))⟩, q13 (q20.run (q29.run i))⟩, q21 (q29.run i)⟩, q24
                                                           (q29.run i)⟩, q30 i⟩) q38 q39 :); (Transfer.doneBase q29.stage _ q43 :) :); (Transfer.discharge _ _ q32 _ _ q28 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q20.stage Type ℝ) q45 :) :); (Transfer.discharge _ _ q23 _ _ q19 q47 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _
                                                           (@Transfer.Prog.models_push q9 (PUnit.{1}) _ q4 _ s _ q10 (@Transfer.Prog.models_empty q9) q11)) q48 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q50 :)
                                                         let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) q8 q40 c
                                                         have q70 := fun (q54 : ShelfModel.Stage) => have q68 := (fun (q55 : ShelfModel.Sample → Alphabet) (q56 : Rep q54 s q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ q55 (@Transfer.Prog.models_empty q54) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q57 :); have q67 := (fun
                                                           (q59 : Reidx q54) (q60 : (i : ShelfModel.Sample) → Alphabet.Claim (q55 (q59.run i))) (q61 : Rep q59.stage c q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ (fun i => q55 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q56 q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet.Claim ρ.2) q8 _ c _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q62 :); have q66 := (@Transfer.Prog.fits.{2, 1} q59.stage
                                                           ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) q65 q15 (fun i => ⟨⟨PUnit.unit, q55 (q59.run i)⟩, q60 i⟩) q63 q64 :);
                                                           (Transfer.doneBase q59.stage _ q66 :) :); (Transfer.discharge _ _ q8 _ _ q58 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Alphabet) q68 :)
                                                         have q91 := fun (q74 : ShelfModel.Stage) => have q89 := (fun (q75 : ShelfModel.Sample → Alphabet) (q76 : Rep q74 s q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ q75 (@Transfer.Prog.models_empty q74) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q77 :); have q88 := (fun
                                                           (q79 : Reidx q74) (q80 : (i : ShelfModel.Sample) → Alphabet.Claim (q75 (q79.run i))) (q81 : Rep q79.stage c q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ (fun i => q75 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q76 q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet.Claim ρ.2) q8 _ c _ q80 q82 q81 :); have q84 := (@Transfer.Prog.rep_read q79.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ =>
                                                           ρ.2.target) q65 q15 (Transfer.doneClose _ _ q70) (fun i => ⟨⟨PUnit.unit, q75 (q79.run i)⟩, q80 i⟩) q83 :); have q85 := (@Transfer.Prog.models_push q79.stage
                                                           ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q15 q40 q16 (fun i => ⟨PUnit.unit, q75 (q79.run i)⟩) (fun i => (q80 i).target) q82 q84 :);
                                                           have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q85 :); have q87 := (@Transfer.Prog.fits q79.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2)
                                                           (fun ρ => ρ.1.2.Sensor ρ.2.target) (fun ρ => ρ.2.sensor) q65 q23 (fun i => ⟨⟨PUnit.unit, q75 (q79.run i)⟩, q80 i⟩) q83 q86 :); (Transfer.doneBase q79.stage _ q87 :) :);
                                                           (Transfer.discharge _ _ q8 _ _ q78 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 2) Alphabet) q89 :)
                                                         have q108 := fun (q94 : ShelfModel.Stage) => have q106 := (fun (q95 : ShelfModel.Sample → Alphabet) (q96 : Rep q94 s q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ q95 (@Transfer.Prog.models_empty q94) q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q97 :); have q105 := (fun
                                                           (q99 : Reidx q94) (q100 : (i : ShelfModel.Sample) → Alphabet.Claim (q95 (q99.run i))) (q101 : Rep q99.stage c q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ (fun i => q95 (q99.run i)) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx q96 q99) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet.Claim ρ.2) q8 _ c _ q100 q102 q101 :); have q104 := (@Transfer.Prog.fits q99.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ℝ) (fun ρ =>
                                                           ρ.2.offset) q65 (fixed ℝ) (fun i => ⟨⟨PUnit.unit, q95 (q99.run i)⟩, q100 i⟩) q103 (@Transfer.tr_std q99.stage Type ℝ) :); (Transfer.doneBase q99.stage _ q104 :) :);
                                                           (Transfer.discharge _ _ q8 _ _ q98 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94 (Type 2) Alphabet) q106 :)
                                                         have q128 := fun (q111 : ShelfModel.Stage) => have q126 := (fun (q112 : ShelfModel.Sample → Alphabet) (q113 : Rep q111 s q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ q112 (@Transfer.Prog.models_empty q111) q113 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q114 :); have q125 := (fun
                                                           (q116 : Reidx q111) (q117 : (i : ShelfModel.Sample) → Alphabet.Claim (q112 (q116.run i))) (q118 : Rep q116.stage c q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) q4 _ s _ (fun i => q112 (q116.run i)) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx q113 q116) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet.Claim ρ.2) q8 _ c _ q117 q119 q118 :); have q121 := (@Transfer.Prog.rep_read q116.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target)
                                                           (fun ρ => ρ.2.target) q65 q15 (Transfer.doneClose _ _ q70) (fun i => ⟨⟨PUnit.unit, q112 (q116.run i)⟩, q117 i⟩) q120 :); have q122 := (@Transfer.Prog.models_push q116.stage
                                                           ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q15 q40 q16 (fun i => ⟨PUnit.unit, q112 (q116.run i)⟩) (fun i => (q117 i).target) q119 q121 :);
                                                           have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q122 :); have q124 := (@Transfer.Prog.fits q116.stage
                                                           ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2.target) (fun ρ => ρ.2.expr) q65 q32 (fun i => ⟨⟨PUnit.unit, q112
                                                           (q116.run i)⟩, q117 i⟩) q120 q123 :); (Transfer.doneBase q116.stage _ q124 :) :); (Transfer.discharge _ _ q8 _ _ q115 q125 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 (Type 2) Alphabet) q126 :)
                                                         have q140 := fun (q1 : ShelfModel.Stage) => have q138 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q136 := (fun (q5 : Reidx q1)
                                                           (q6 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q5.run i))) (q7 : Rep q5.stage c q6) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2
                                                           (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q8 _ c _ q6 q53 q7 :);
                                                           have q72 := (@Transfer.Prog.rep_read q5.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) q65 q15
                                                           (Transfer.doneClose _ _ q70) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, q6 i⟩) q71 :); have q73 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                           ρ.2.Target) q15 q40 q16 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun i => (q6 i).target) q53 q72 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q91) _ q71 :); have q93 := (@Transfer.Prog.models_push q5.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q23 q41
                                                           (sensor c) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, (q6 i).target⟩) (fun i => (q6 i).sensor) q73 q92 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q108) _ q71 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (offset c) _ (fun i => (q6 i).offset) q93 q109 :);
                                                           have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q128) _ q71 :); have q130 := (@Transfer.Prog.models_push q5.stage
                                                           ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q32 q42 (expr c) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                                                           (q5.run i)⟩, (q6 i).target⟩, (q6 i).sensor⟩, (q6 i).offset⟩) (fun i => (q6 i).expr) q110 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q52) _ q130 :); have q132 := (Transfer.tr_eq _ _ (see (sensor c) (offset c) (expr c)) _ _ _ q131 q7 :); have q134 := (fun (q133 : ShelfModel.Sample) => @q0
                                                           (q2 (q5.run q133)) (q6 q133) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q132 q134) :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                           (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q136 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q138 :)
                                                         exact Transfer.doneClose _ _ q140); clear s c eta; intro s c); rfl

theorem form : ∃ a r d, ∃ x : Expr a, c = see r d x := ⟨_,_,_,_,c.eta.symm⟩

/-- Bundle a test on all components. -/
def Has (P : (a : Target s) → Sensor a → ℝˢ → Expr a → Prop) (c : Claim s) :=
  P _ c.sensor c.offset c.expr

theorem injective {r t : Sensor a} {d e : ℝˢ} {x y}
    (h : see r d x = see t e y) : r = t ∧ d = e ∧ x = y := by
  (suffices q0 : ∀ {s : Alphabet} {a : s.Target} {r : s.Sensor a} {d : ℝ} {x : Alphabet.Expr s a} {t : s.Sensor a} {e : ℝ} {y : Alphabet.Expr s a}, { target := a, sensor := r, offset := d, expr := x : Alphabet.Claim s } = { target := a, sensor := t, offset := e, expr := y } → r = t ∧ d = e ∧ x = y from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q8 := targets s
      let q15 := sensors a
      let q24 := exprs a
      let q67 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) a
      have q77 := fun (q40 : ShelfModel.Stage) => have q75 := (fun (q41 : ShelfModel.Sample → Alphabet) (q42 : Rep q40 s q41) => have q73 := (fun (q43 : Reidx q40) (q44 : (i : ShelfModel.Sample) → (q41 (q43.run i)).Target)
        (q45 : Rep q43.stage a q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q41 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q42 q43) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ a _ q44 q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q47 :); have q72 := (fun (q49 : Reidx q43.stage) (q50 : (i : ShelfModel.Sample) → (q41 (q43.run
        (q49.run i))).Sensor (q44 (q49.run i))) (q51 : Rep q49.stage r q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q41 (q43.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx
        (Rep.reidx q42 q43) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q44 (q49.run i)) q54 (Rep.reidx q45 q49) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q55 :); have q70 := (fun (q52 : ShelfModel.Sample → ℝ) (q53 : Rep q49.stage d q52) => have q69 := (fun (q57 : Reidx q49.stage) (q58 : (i : ShelfModel.Sample) → Alphabet.Expr (q41 (q43.run (q49.run
        (q57.run i)))) (q44 (q49.run (q57.run i)))) (q59 : Rep q57.stage x q58) => have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q43) q49) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q41
        (q43.run (q49.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q44 (q49.run (q57.run i))) q61 (Rep.reidx
        (Rep.reidx q45 q49) q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q15 _ r _ (fun i => q50 (q57.run i)) q62 (Rep.reidx q51 q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
        (fun i => q52 (q57.run i)) q63 (Rep.reidx q53 q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q24 _ x _ q58 q64 q59 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Claim ρ.2) _ _ q61 :); have q68 := (@Transfer.Prog.fits q57.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
        Alphabet.Claim ρ.1.1.1.1.2) (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        ρ.1.2.Sensor ρ.2) q15 q67 r) d) x) (claims s) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q41 (q43.run (q49.run (q57.run i)))⟩, q44 (q49.run (q57.run i))⟩, q50 (q57.run i)⟩, q52 (q57.run i)⟩, q58 i⟩) q65 q66 :);
        (Transfer.doneBase q57.stage _ q68 :) :); (Transfer.discharge _ _ q24 _ _ q56 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49.stage Type ℝ) q70 :) :); (Transfer.discharge _ _ q15 _ _ q48 q72 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q40 _ _ _ _ (@Transfer.Prog.models_push q40 (PUnit.{1}) _ q4 _ s _ q41 (@Transfer.Prog.models_empty q40) q42)) q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 2) Alphabet) q75 :)
      have q123 := fun (q87 : ShelfModel.Stage) => have q121 := (fun (q88 : ShelfModel.Sample → Alphabet) (q89 : Rep q87 s q88) => have q119 := (fun (q90 : Reidx q87) (q91 : (i : ShelfModel.Sample) → (q88 (q90.run i)).Target)
        (q92 : Rep q90.stage a q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q88 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q89 q90) :); have q94 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ a _ q91 q93 q92 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q94 :); have q118 := (fun (q96 : Reidx q90.stage) (q97 : (i : ShelfModel.Sample) → (q88 (q90.run
        (q96.run i))).Sensor (q91 (q96.run i))) (q98 : Rep q96.stage t q97) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q88 (q90.run (q96.run i))) (@Transfer.Prog.models_empty q96.stage) (Rep.reidx
        (Rep.reidx q89 q90) q96) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q91 (q96.run i)) q101 (Rep.reidx q92 q96) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q102 :); have q116 := (fun (q99 : ShelfModel.Sample → ℝ) (q100 : Rep q96.stage e q99) => have q115 := (fun (q104 : Reidx q96.stage) (q105 : (i : ShelfModel.Sample) → Alphabet.Expr (q88 (q90.run (q96.run
        (q104.run i)))) (q91 (q96.run (q104.run i)))) (q106 : Rep q104.stage y q105) => have q107 := (Rep.reidx (Rep.reidx (Rep.reidx q89 q90) q96) q104 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i =>
        q88 (q90.run (q96.run (q104.run i)))) (@Transfer.Prog.models_empty q104.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q91 (q96.run (q104.run i))) q108 (Rep.reidx
        (Rep.reidx q92 q96) q104) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q15 _ t _ (fun i => q97 (q104.run i)) q109 (Rep.reidx q98 q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ e _ (fun i => q99 (q104.run i)) q110 (Rep.reidx q100 q104) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q24 _ y _ q105 q111 q106 :); have q113 := (Transfer.Prog.rep_readType _
        (fun ρ => Alphabet.Claim ρ.2) _ _ q108 :); have q114 := (@Transfer.Prog.fits q104.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
        Alphabet.Claim ρ.1.1.1.1.2) (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ =>
        ρ.1.2.Sensor ρ.2) q15 q67 t) e) y) (claims s) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q88 (q90.run (q96.run (q104.run i)))⟩, q91 (q96.run (q104.run i))⟩, q97 (q104.run i)⟩, q99 (q104.run i)⟩, q105 i⟩) q112 q113 :);
        (Transfer.doneBase q104.stage _ q114 :) :); (Transfer.discharge _ _ q24 _ _ q103 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96.stage Type ℝ) q116 :) :); (Transfer.discharge _ _ q15 _ _ q95 q118 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q87 _ _ _ _ (@Transfer.Prog.models_push q87 (PUnit.{1}) _ q4 _ s _ q88 (@Transfer.Prog.models_empty q87) q89)) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 2) Alphabet) q121 :)
      have q149 := fun (q1 : ShelfModel.Stage) => have q147 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q145 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).Target)
        (q7 : Rep q5.stage a q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.Target) q8 _ a _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q10 :); have q144 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q5.run (q12.run i))).Sensor
        (q6 (q12.run i))) (q14 : Rep q12.stage r q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run i)) q18 (Rep.reidx q7 q12) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q19 :); have q142 := (fun
        (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q12.stage d q16) => have q141 := (fun (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q5.run (q12.run (q21.run i)))) (q6 (q12.run (q21.run i))))
        (q23 : Rep q21.stage x q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run (q21.run i))) q25 (Rep.reidx (Rep.reidx q7 q12) q21) :); have q27 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q26 :); have q140 := (fun (q28 : Reidx q21.stage) (q29 : (i : ShelfModel.Sample) → (q2 (q5.run (q12.run (q21.run (q28.run i))))).Sensor (q6 (q12.run (q21.run (q28.run i)))))
        (q30 : Rep q28.stage t q29) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q21) q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q21.run
        (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run (q21.run (q28.run i)))) q34 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q12) q21) q28) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q35 :); have q138 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q28.stage e q31) => have q137 := (fun
        (q37 : Reidx q28.stage) (q38 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q5.run (q12.run (q21.run (q28.run (q37.run i)))))) (q6 (q12.run (q21.run (q28.run (q37.run i)))))) (q39 : Rep q37.stage y q38) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q21.run (q28.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ s _ q33 q37) :);
        have q79 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q21) q28) q37 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run (q21.run (q28.run (q37.run i))))) q78 q79 :);
        have q81 := (Rep.reidx (@Rep.reidx _ q15 _ r _ (@Rep.reidx _ q15 _ r q13 q14 q21) q28) q37 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q15 _ r _ (fun i => q13 (q21.run (q28.run (q37.run i)))) q80 q81 :);
        have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q21) q28) q37 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q16 (q21.run (q28.run (q37.run i)))) q82 q83 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q24 _ x _ (fun i => q22 (q28.run (q37.run i))) q84 (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x q22 q23 q28) q37) :);
        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q85 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q15 _ t _ (fun i => q29 (q37.run i)) q80
        (@Rep.reidx _ q15 _ t q29 q30 q37) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ (fun i => q31 (q37.run i)) q124 (Rep.reidx q32 q37) :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q24 _ y _ q38 q125 q39 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q123) _ q126 :); have q128 := (Transfer.tr_eq _ _ (see r d x) (see t e y) _ _ q86 q127 :);
        have q136 := (fun (q129 : Reidx q37.stage) (q130 : ∀ (i : ShelfModel.Sample), Eq (α := Alphabet.Claim (q2 (q5.run (q12.run (q21.run (q28.run (q37.run
        (q129.run i)))))))) { target := q6 (q12.run (q21.run (q28.run (q37.run (q129.run i))))), sensor := q13 (q21.run (q28.run (q37.run (q129.run i)))), offset := q16 (q21.run (q28.run (q37.run (q129.run i)))), expr := q22 (q28.run
        (q37.run (q129.run i))) } { target := q6 (q12.run (q21.run (q28.run (q37.run (q129.run i))))), sensor := q29 (q37.run (q129.run i)), offset := q31 (q37.run (q129.run i)), expr := q38 (q129.run i) }) =>
        have q131 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x q22 q23 q28) q37) q129) (@Rep.reidx _ q24 _ y q38 q39 q129) :); have q132 := (Transfer.tr_and _ _ _ _
        (@Transfer.tr_eq _ _ _ d e _ _ (@Rep.reidx _ _ _ d _ q83 q129) (@Rep.reidx _ _ _ e _ (Rep.reidx q32 q37) q129)) q131 :); have q133 := (Transfer.tr_and _ _ _ _ (@Transfer.tr_eq _ q15 _ r t _ _ (@Rep.reidx _ q15 _ r _ q81 q129)
        (@Rep.reidx _ q15 _ t _ (@Rep.reidx _ q15 _ t q29 q30 q37) q129)) q132 :); have q135 := (Transfer.finish _ _ q133 (fun (q134 : ShelfModel.Sample) => q0 (q130 q134)) :); (Transfer.doneBase q129.stage _ q135 :) :);
        (Transfer.dischargeProof _ _ _ h _ q128 q136 :) :); (Transfer.discharge _ _ q24 _ _ q36 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q138 :) :); (Transfer.discharge _ _ q15 _ _ q27 q140 :) :);
        (Transfer.discharge _ _ q24 _ _ q20 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q142 :) :); (Transfer.discharge _ _ q15 _ _ q11 q144 :) :); (Transfer.discharge _ _ q8 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q147 :)
      exact Transfer.doneClose _ _ q149); clear s a injective r t d e x y h; intro s a r d x t e y h); simpa using h

@[simp] theorem target_see (r : Sensor a) (d)
  (x) : (see r d x).target = a := by (suffices q0 : ∀ {s : Alphabet} {a : s.Target} (r : s.Sensor a) (d : ℝ) (x : Alphabet.Expr s a), { target := a, sensor := r, offset := d, expr := x : Alphabet.Claim s }.target = a from (by
                                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                                     let q4 := fixed Alphabet
                                                                                     let q8 := targets s
                                                                                     let q29 := see r d x
                                                                                     let q33 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s
                                                                                     have q39 := fun (q23 : ShelfModel.Stage) => have q37 := (fun (q24 : ShelfModel.Sample → Alphabet) (q25 : Rep q23 s q24) => have q35 := (fun
                                                                                       (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → Alphabet.Claim (q24 (q26.run i))) (q28 : Rep q26.stage q29 q27) =>
                                                                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage)
                                                                                       (Rep.reidx q25 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) (claims s) _ q29 _ q27 q30 q28 :);
                                                                                       have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q30 :); have q34 := (@Transfer.Prog.fits q26.stage
                                                                                       ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ => ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
                                                                                       (fun ρ => Alphabet.Claim ρ.2) (claims s) q33 q29) q8 (fun i => ⟨⟨PUnit.unit, q24 (q26.run i)⟩, q27 i⟩) q31 q32 :);
                                                                                       (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23
                                                                                       (PUnit.{1}) _ q4 _ s _ q24 (@Transfer.Prog.models_empty q23) q25)) q35 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Alphabet) q37 :)
                                                                                     have q78 := fun (q41 : ShelfModel.Stage) => have q76 := (fun (q42 : ShelfModel.Sample → Alphabet) (q43 : Rep q41 s q42) =>
                                                                                       have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q42 (@Transfer.Prog.models_empty q41) q43 :);
                                                                                       have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q44 :); have q75 := (fun (q46 : Reidx q41) (q47 : (i : ShelfModel.Sample) → (q42
                                                                                       (q46.run i)).Target) (q48 : Rep q46.stage a q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q42 (q46.run i))
                                                                                       (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q43 q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ q47 q49 q48 :);
                                                                                       have q51 := (@Transfer.Prog.rep_readType q46.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (Transfer.Prog.push
                                                                                       ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q8 q33 a) (fun i => ⟨⟨PUnit.unit, q42 (q46.run i)⟩, q47 i⟩) q50 :); have q74 := (fun
                                                                                       (q52 : Reidx q46.stage) (q53 : (i : ShelfModel.Sample) → (q42 (q46.run (q52.run i))).Sensor (q47 (q52.run i))) (q54 : Rep q52.stage r q53) =>
                                                                                       have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q42 (q46.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage)
                                                                                       (Rep.reidx (Rep.reidx q43 q46) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q47 (q52.run i)) q57
                                                                                       (Rep.reidx q48 q52) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q58 :); have q72 := (fun
                                                                                       (q55 : ShelfModel.Sample → ℝ) (q56 : Rep q52.stage d q55) => have q71 := (fun (q60 : Reidx q52.stage) (q61 : (i : ShelfModel.Sample) → Alphabet.Expr (q42
                                                                                       (q46.run (q52.run (q60.run i)))) (q47 (q52.run (q60.run i)))) (q62 : Rep q60.stage x q61) => have q63 := (Rep.reidx (Rep.reidx
                                                                                       (Rep.reidx q43 q46) q52) q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q42 (q46.run (q52.run (q60.run i))))
                                                                                       (@Transfer.Prog.models_empty q60.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q47 (q52.run
                                                                                       (q60.run i))) q64 (Rep.reidx (Rep.reidx q48 q52) q60) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) _ r _
                                                                                       (fun i => q53 (q60.run i)) q65 (Rep.reidx q54 q60) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q55
                                                                                       (q60.run i)) q66 (Rep.reidx q56 q60) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2)
                                                                                       (exprs a) _ x _ q61 q67 q62 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q64 :);
                                                                                       have q70 := (@Transfer.Prog.fits q60.stage
                                                                                       ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                                                       Alphabet.Claim ρ.1.1.1.1.2) (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push
                                                                                       ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a)
                                                                                       (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                                                       ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                                       ρ.2.Target) q8 q33 a) r) d) x) (claims s) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q42 (q46.run (q52.run (q60.run i)))⟩, q47 (q52.run (q60.run i))⟩, q53
                                                                                       (q60.run i)⟩, q55 (q60.run i)⟩, q61 i⟩) q68 q69 :); (Transfer.doneBase q60.stage _ q70 :) :); (Transfer.discharge _ _ (exprs a) _ _ q59 q71 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52.stage Type ℝ) q72 :) :); (Transfer.discharge _ _ (sensors a) _ _ q51 q74 :) :);
                                                                                       (Transfer.discharge _ _ q8 _ _ q45 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 2) Alphabet) q76 :)
                                                                                     have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q95 := (fun (q5 : Reidx q1)
                                                                                       (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).Target) (q7 : Rep q5.stage a q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
                                                                                       (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                       ρ.2.Target) q8 _ a _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q10 :); have q94 := (fun
                                                                                       (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q5.run (q12.run i))).Sensor (q6 (q12.run i))) (q14 : Rep q12.stage r q13) =>
                                                                                       have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
                                                                                       (Rep.reidx (Rep.reidx q3 q5) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run i)) q17
                                                                                       (Rep.reidx q7 q12) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q18 :); have q92 := (fun
                                                                                       (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q12.stage d q15) => have q91 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → Alphabet.Expr (q2
                                                                                       (q5.run (q12.run (q20.run i)))) (q6 (q12.run (q20.run i)))) (q22 : Rep q20.stage x q21) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                       Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
                                                                                       (Rep.reidx q3 q5) q12) q20) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q8 _ a _ (fun i => q6 (q12.run (q20.run i))) q40
                                                                                       (Rep.reidx (Rep.reidx q7 q12) q20) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q13
                                                                                       (q20.run i)) q79 (Rep.reidx q14 q20) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q15 (q20.run i)) q80
                                                                                       (Rep.reidx q16 q20) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ q21 q81 q22 :);
                                                                                       have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q82 :); have q84 := (@Transfer.Prog.models_push q20.stage
                                                                                       ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) (claims s) q33 q29 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q20.run i)))⟩) (fun i =>
                                                                                       { target := q6 (q12.run (q20.run i)), sensor := q13 (q20.run i), offset := q15 (q20.run i), expr := q21 i }) q40 q83 :);
                                                                                       have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q84 :); have q86 := (Transfer.tr_eq _ _ (target q29) _ _ _ q85 (Rep.reidx
                                                                                       (Rep.reidx q7 q12) q20) :); have q89 := (fun (q87 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run (q20.run q87)))) (q6 (q12.run (q20.run q87))) (q13
                                                                                       (q20.run q87)) (q15 (q20.run q87)) (q21 q87) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q86 q89) :) :); (Transfer.discharge _ _
                                                                                       (exprs a) _ _ q19 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q92 :) :); (Transfer.discharge _ _
                                                                                       (sensors a) _ _ q11 q94 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                                       (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q95 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q97 :)
                                                                                     exact Transfer.doneClose _ _ q99); clear s a target_see r d x; intro s a r d x); rfl

@[simp] theorem has_see {P} {r : Sensor a} {d} {x} : Has P (see r d x) ↔ P a r d x := by
  generalize h : see r d x = c'
  obtain rfl : a = c'.target := by simp [← h]
  obtain ⟨rfl,rfl,rfl⟩ := injective (h.trans c'.eta.symm)
  rfl

end Claim

namespace Op

variable (u v : Op s)

def run (c : Claim s) : Claim s := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op (delta% ρ.2)) × Alphabet.Claim (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Claim (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Alphabet.Op.claim (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op (delta% ρ.2)) (fun ρ => Alphabet.Claim (delta% (delta% ρ.1).2)) (claims s) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op (delta% ρ.2)) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) u) c) (claims s) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Op (q2
                                          (q4.run i))) (q6 : Rep q4.stage u q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage c q8) =>
                                          have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                          have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                          Alphabet.Claim ρ.1.2) (claims s) _ c _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                          ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Op.claim ρ.1.2 ρ.2) (Transfer.Prog.push
                                          ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Alphabet.Claim ρ.1.2) (claims s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s)
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) u) c) (claims s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :);
                                          (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (claims s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                          (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q19 :)
                                        exact Transfer.doneClose _ _ q21))

/-- Rewrite the expressions by the given `Op` (no shift in observation offsets). -/
def load (g : Guard s) : Guard s := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op (delta% ρ.2)) × Finset (Alphabet.Claim (delta% (delta% ρ.1).2))) (fun ρ => Alphabet.Guard (delta% (delta% (delta% ρ.1).1).2))
  (fun ρ => Alphabet.Op.load (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op (delta% ρ.2)) (fun ρ => Finset (Alphabet.Claim (delta% (delta% ρ.1).2))) (HFinset (claims s))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op (delta% ρ.2)) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) u) g) (HFinset (claims s)) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Op (q2
                                           (q4.run i))) (q6 : Rep q4.stage u q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 (q4.run i)))
                                           (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q4.stage)
                                           (@Rep.reidx q1 _ _ s q2 q3 q4))) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Finset
                                           (Alphabet.Claim (q2 (q4.run (q9.run i))))) (q11 : Rep q9.stage g q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q9.run i)))
                                           (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q5 (q9.run i)) q12
                                           (Rep.reidx q6 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (HFinset (claims s)) _ g _ q10 q13 q11 :); have q15 := (Transfer.Prog.fits _ (fun ρ =>
                                           Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) _ (HFinset (claims s)) _ q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                           (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q12))) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q8 q16 :) :);
                                           (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q20 :)
                                         exact Transfer.doneClose _ _ q22))

@[simp] theorem run_see (r : Sensor a) (d) (x) :
    u.run (see r d x) = see r d (u ⋆ₑ x) := by (suffices q0 : ∀ {s : Alphabet} (u : Alphabet.Op s) {a : s.Target} (r : s.Sensor a) (d : ℝ)
                                                  (x : Alphabet.Expr s a), Alphabet.Op.claim u { target := a, sensor := r, offset := d, expr := x } = { target := a, sensor := r, offset := d, expr := DFunLike.coe (u a) x } from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q4 := fixed Alphabet
                                                   let q11 := targets s
                                                   let q18 := sensors a
                                                   let q27 := exprs a
                                                   let q37 := claims s
                                                   let q38 := see r d x
                                                   let q43 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s
                                                   let q44 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) q43 u
                                                   have q52 := fun (q28 : ShelfModel.Stage) => have q50 := (fun (q29 : ShelfModel.Sample → Alphabet) (q30 : Rep q28 s q29) => have q48 := (fun (q31 : Reidx q28)
                                                     (q32 : (i : ShelfModel.Sample) → Alphabet.Op (q29 (q31.run i))) (q33 : Rep q31.stage u q32) => have q46 := (fun (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → Alphabet.Claim
                                                     (q29 (q31.run (q34.run i)))) (q36 : Rep q34.stage q38 q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q29 (q31.run (q34.run i)))
                                                     (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q30 q31) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q32
                                                     (q34.run i)) q39 (Rep.reidx q33 q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q37 _ q38 _ q35 q40 q36 :); have q42 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => Alphabet.Claim ρ.2) _ _ q39 :); have q45 := (@Transfer.Prog.fits q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Alphabet.Claim ρ.1.2) (fun ρ =>
                                                     Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Op.claim ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Alphabet.Claim ρ.1.2) q37 q44 q38) q37
                                                     (fun i => ⟨⟨⟨PUnit.unit, q29 (q31.run (q34.run i))⟩, q32 (q34.run i)⟩, q35 i⟩) q41 q42 :); (Transfer.doneBase q34.stage _ q45 :) :); (Transfer.discharge _ _ q37 _ _
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q28 q4 _ s q29 q30 q31))) q46 :) :);
                                                     (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ q4 _ s _ q29 (@Transfer.Prog.models_empty q28) q30)) q48 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Alphabet) q50 :)
                                                   let q85 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                     ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q11 q43 a) r) d
                                                   have q94 := fun (q56 : ShelfModel.Stage) => have q92 := (fun (q57 : ShelfModel.Sample → Alphabet) (q58 : Rep q56 s q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) q4 _ s _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q59 :); have q91 := (fun (q61 : Reidx q56)
                                                     (q62 : (i : ShelfModel.Sample) → (q57 (q61.run i)).Target) (q63 : Rep q61.stage a q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q57 (q61.run i))
                                                     (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q58 q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ q62 q64 q63 :);
                                                     have q66 := (@Transfer.Prog.rep_readType q61.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                     ρ.2.Target) q11 q43 a) (fun i => ⟨⟨PUnit.unit, q57 (q61.run i)⟩, q62 i⟩) q65 :); have q90 := (fun (q67 : Reidx q61.stage) (q68 : (i : ShelfModel.Sample) → (q57 (q61.run
                                                     (q67.run i))).Sensor (q62 (q67.run i))) (q69 : Rep q67.stage r q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q57 (q61.run (q67.run i)))
                                                     (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx q58 q61) q67) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q62 (q67.run i)) q72
                                                     (Rep.reidx q63 q67) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q73 :); have q88 := (fun (q70 : ShelfModel.Sample → ℝ)
                                                     (q71 : Rep q67.stage d q70) => have q87 := (fun (q75 : Reidx q67.stage) (q76 : (i : ShelfModel.Sample) → Alphabet.Expr (q57 (q61.run (q67.run (q75.run i)))) (q62 (q67.run (q75.run i))))
                                                     (q77 : Rep q75.stage x q76) => have q78 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q61) q67) q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q57
                                                     (q61.run (q67.run (q75.run i)))) (@Transfer.Prog.models_empty q75.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q62 (q67.run
                                                     (q75.run i))) q79 (Rep.reidx (Rep.reidx q63 q67) q75) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q18 _ r _ (fun i => q68 (q75.run i)) q80
                                                     (Rep.reidx q69 q75) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q70 (q75.run i)) q81 (Rep.reidx q71 q75) :);
                                                     have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ x _ q76 q82 q77 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Alphabet.Claim ρ.2) _ _ q79 :); have q86 := (@Transfer.Prog.fits q75.stage
                                                     ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
                                                     { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ =>
                                                     Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 q85 x) q37 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q57 (q61.run (q67.run (q75.run i)))⟩, q62 (q67.run (q75.run i))⟩, q68 (q75.run i)⟩, q70
                                                     (q75.run i)⟩, q76 i⟩) q83 q84 :); (Transfer.doneBase q75.stage _ q86 :) :); (Transfer.discharge _ _ q27 _ _ q74 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q67.stage Type ℝ) q88 :) :); (Transfer.discharge _ _ q18 _ _ q66 q90 :) :); (Transfer.discharge _ _ q11 _ _ q60 q91 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 2) Alphabet) q92 :)
                                                   have q139 := fun (q102 : ShelfModel.Stage) => have q137 := (fun (q103 : ShelfModel.Sample → Alphabet) (q104 : Rep q102 s q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) q4 _ s _ q103 (@Transfer.Prog.models_empty q102) q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q105 :); have q136 := (fun (q107 : Reidx q102)
                                                     (q108 : (i : ShelfModel.Sample) → (q103 (q107.run i)).Target) (q109 : Rep q107.stage a q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q103
                                                     (q107.run i)) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx q104 q107) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ q108 q110 q109 :);
                                                     have q112 := (@Transfer.Prog.rep_readType q107.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                     ρ.2.Target) q11 q43 a) (fun i => ⟨⟨PUnit.unit, q103 (q107.run i)⟩, q108 i⟩) q111 :); have q135 := (fun (q113 : Reidx q107.stage) (q114 : (i : ShelfModel.Sample) → (q103 (q107.run
                                                     (q113.run i))).Sensor (q108 (q113.run i))) (q115 : Rep q113.stage r q114) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q103 (q107.run (q113.run i)))
                                                     (@Transfer.Prog.models_empty q113.stage) (Rep.reidx (Rep.reidx q104 q107) q113) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q108
                                                     (q113.run i)) q118 (Rep.reidx q109 q113) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q119 :); have q133 := (fun (q116 : ShelfModel.Sample → ℝ)
                                                     (q117 : Rep q113.stage d q116) => have q132 := (fun (q121 : Reidx q113.stage) (q122 : (i : ShelfModel.Sample) → Alphabet.Expr (q103 (q107.run (q113.run (q121.run i)))) (q108 (q113.run
                                                     (q121.run i)))) (q123 : Rep q121.stage (act u x) q122) => have q124 := (Rep.reidx (Rep.reidx (Rep.reidx q104 q107) q113) q121 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) q4 _ s _ (fun i => q103 (q107.run (q113.run (q121.run i)))) (@Transfer.Prog.models_empty q121.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ρ.2.Target) q11 _ a _ (fun i => q108 (q113.run (q121.run i))) q125 (Rep.reidx (Rep.reidx q109 q113) q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ρ.1.2.Sensor ρ.2) q18 _ r _ (fun i => q114 (q121.run i)) q126 (Rep.reidx q115 q121) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q116
                                                     (q121.run i)) q127 (Rep.reidx q117 q121) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ (act u x) _ q122 q128 q123 :);
                                                     have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q125 :); have q131 := (@Transfer.Prog.fits q121.stage
                                                     ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
                                                     { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ =>
                                                     Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 q85 (act u x)) q37 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q103 (q107.run (q113.run (q121.run i)))⟩, q108 (q113.run (q121.run i))⟩, q114 (q121.run i)⟩, q116
                                                     (q121.run i)⟩, q122 i⟩) q129 q130 :); (Transfer.doneBase q121.stage _ q131 :) :); (Transfer.discharge _ _ q27 _ _ q120 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q113.stage Type ℝ) q133 :) :); (Transfer.discharge _ _ q18 _ _ q112 q135 :) :); (Transfer.discharge _ _ q11 _ _ q106 q136 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 (Type 2) Alphabet) q137 :)
                                                   have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q154 := (fun (q5 : Reidx q1)
                                                     (q6 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q5.run i))) (q7 : Rep q5.stage u q6) => have q152 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → (q2 (q5.run
                                                     (q8.run i))).Target) (q10 : Rep q8.stage a q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run i)))
                                                     (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ q9 q12 q10 :);
                                                     have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q13 :); have q151 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q5.run (q8.run
                                                     (q15.run i)))).Sensor (q9 (q15.run i))) (q17 : Rep q15.stage r q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q15.run i))))
                                                     (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q9
                                                     (q15.run i)) q21 (Rep.reidx q10 q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q149 := (fun (q19 : ShelfModel.Sample → ℝ)
                                                     (q20 : Rep q15.stage d q19) => have q148 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q5.run (q8.run (q15.run (q24.run i))))) (q9 (q15.run
                                                     (q24.run i)))) (q26 : Rep q24.stage x q25) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q24 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet) q4 _ s _ (fun i => q2 (q5.run (q8.run (q15.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q6 (q8.run (q15.run (q24.run i)))) q54 (Rep.reidx (Rep.reidx (Rep.reidx q7 q8) q15) q24) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ρ.2.Target) q11 _ a _ (fun i => q9 (q15.run (q24.run i))) q54 (@Rep.reidx _ q11 _ a _ (Rep.reidx q10 q15) q24) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ρ.1.2.Sensor ρ.2) q18 _ r _ (fun i => q16 (q24.run i)) q95 (Rep.reidx q17 q24) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q19 (q24.run i)) q96
                                                     (Rep.reidx q20 q24) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ x _ q25 q97 q26 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q94) _ q98 :); have q100 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Alphabet.Claim ρ.1.2) q37 q44 q38
                                                     (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q24.run i))))⟩, q6 (q8.run (q15.run (q24.run i)))⟩) (fun i =>
                                                     { target := q9 (q15.run (q24.run i)), sensor := q16 (q24.run i), offset := q19 (q24.run i), expr := q25 i }) q55 q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q52) _ q100 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@act._proof_1 s a u x) _ (@Transfer.Prog.models_push _ _ _ q27 _ x _ q25
                                                     (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q95 (Rep.reidx (Rep.reidx (Rep.reidx q7 q8) q15) q24)) q26) :); have q141 := (@Transfer.Prog.models_push q24.stage
                                                     ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 q85 (act u x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run
                                                     (q8.run (q15.run (q24.run i))))⟩, q9 (q15.run (q24.run i))⟩, q16 (q24.run i)⟩, q19 (q24.run i)⟩) (fun i => DFunLike.coe (q6 (q8.run (q15.run (q24.run i))) (q9 (q15.run (q24.run i))))
                                                     (q25 i)) q97 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q141 :); have q143 := (Transfer.tr_eq _ _ (run u q38) (see r d
                                                     (act u x)) _ _ q101 q142 :); have q146 := (fun (q144 : ShelfModel.Sample) => @q0 (q2 (q5.run (q8.run (q15.run (q24.run q144))))) (q6 (q8.run (q15.run (q24.run q144)))) (q9 (q15.run
                                                     (q24.run q144))) (q16 (q24.run q144)) (q19 (q24.run q144)) (q25 q144) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q143 q146) :) :);
                                                     (Transfer.discharge _ _ q27 _ _ q23 q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q149 :) :); (Transfer.discharge _ _ q18 _ _ q14 q151 :) :);
                                                     (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
                                                     (@Rep.reidx q1 q4 _ s q2 q3 q5))) q152 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2
                                                     (@Transfer.Prog.models_empty q1) q3)) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q156 :)
                                                   exact Transfer.doneClose _ _ q158); clear s a u run_see r d x; intro s u a r d x); rfl

end Op

scoped infixr:73 " ▷ " => Op.load

namespace Op

variable (u v : Op s)

theorem mem_load {c} {g} : c ∈ u ▷ g ↔ ∃ c' ∈ g, u.run c' = c := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : Alphabet.Op x5), ∀ {x7 : Finset (Alphabet.Claim x5)}, ∀ {x8 : Alphabet.Claim x5}, @Iff (@Membership.mem (Alphabet.Claim x5) (Finset (Alphabet.Claim x5)) _ (Alphabet.Op.load x6 x7) x8)
     (∃ c' ∈ x7, Alphabet.Op.claim x6 c' = x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q8 := ops s
      let q9 := claims s
      let q15 := HFinset q9
      let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) u
      have q45 := fun (q22 : ShelfModel.Stage) => have q43 := (fun (q23 : ShelfModel.Sample → Alphabet) (q24 : Rep q22 s q23) => have q41 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Alphabet.Op (q23 (q25.run i)))
        (q27 : Rep q25.stage u q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q23 (q25.run i))) (@Transfer.Prog.models_empty q25.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 q4 _ s q23 q24 q25))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q28 :); have q40 := (fun (q30 : Reidx q25.stage) (q31 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q23 (q25.run (q30.run i))))) (q32 : Rep q30.stage g q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q23 (q25.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q24 q25) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q26
        (q30.run i)) q33 (Rep.reidx q27 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q15 _ g _ q31 q34 q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q23 (q25.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q36 :); have q39 := (@Transfer.Prog.fits q30.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q15 q38 g) q15 (fun i => ⟨⟨⟨PUnit.unit, q23 (q25.run (q30.run i))⟩, q26 (q30.run i)⟩, q31 i⟩) q35 q37 :);
        (Transfer.doneBase q30.stage _ q39 :) :); (Transfer.discharge _ _ q15 _ _ q29 q40 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ q4 _ s _ q23
        (@Transfer.Prog.models_empty q22) q24)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Alphabet) q43 :)
      have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q96 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q5.run i)))
        (q7 : Rep q5.stage u q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ s q2 q3 q5))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q10 :); have q95 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q5.run (q12.run i))))) (q14 : Rep q12.stage g q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q16 :); have q94 := (fun
        (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q5.run (q12.run (q18.run i))))) (q20 : Rep q18.stage c q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q2 (q5.run (q12.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
        (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q5) q12) q18))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q6 (q12.run (q18.run i))) q46 (Rep.reidx
        (Rep.reidx q7 q12) q18) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q15 _ g _ (fun i => q13 (q18.run i)) q47 (Rep.reidx q14 q18) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q45) _ q48 :); have q50 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty q9) (load u g) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q5.run (q12.run (q18.run i))))⟩) (fun i => Alphabet.Op.load (q6 (q12.run (q18.run i))) (q13 (q18.run i))) q21 q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ c _ q19 q50 q20 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :); have q88 := (fun (q53 : Obj.El q9) (q54 : Reidx q18.stage)
        (q55 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q5.run (q12.run (q18.run (q54.run i)))))) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _
        (fun i => Alphabet.Claim (q2 (q5.run (q12.run (q18.run (q54.run i)))))) (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
        (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) q54))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q18.run
        (q54.run i))) q57 (@Rep.reidx _ q15 _ g _ (Rep.reidx q14 q18) q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q53 _ q55 q58 q56 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q59 :);
        have q81 := (fun (q61 : ShelfModel.Stage) => have q79 := (fun (q62 : ShelfModel.Sample → Alphabet) (q63 : Rep q61 s q62) => have q77 := (fun (q64 : Reidx q61) (q65 : (i : ShelfModel.Sample) → Alphabet.Op (q62 (q64.run i)))
        (q66 : Rep q64.stage u q65) => have q75 := (fun (q67 : Reidx q64.stage) (q68 : (i : ShelfModel.Sample) → Alphabet.Claim (q62 (q64.run (q67.run i)))) (q69 : Rep q67.stage q53 q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q62 (q64.run (q67.run i))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx q63 q64) q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q65
        (q67.run i)) q70 (Rep.reidx q66 q67) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q9 _ q53 _ q68 q71 q69 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q70 :);
        have q74 := (@Transfer.Prog.fits q67.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Op.claim ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Alphabet.Claim ρ.1.2) q9 q38 q53) q9 (fun i => ⟨⟨⟨PUnit.unit, q62 (q64.run (q67.run i))⟩, q65 (q67.run i)⟩, q68 i⟩) q72 q73 :); (Transfer.doneBase q67.stage _ q74 :) :);
        (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q61 q4 _ s q62 q63 q64))) q75 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q61 _ _ _ _ (@Transfer.Prog.models_push q61 (PUnit.{1}) _ q4 _ s _ q62 (@Transfer.Prog.models_empty q61) q63)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q61 (Type 2) Alphabet) q79 :) :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) q54 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q12.run
        (q18.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q6 (q12.run (q18.run (q54.run i)))) q83 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q12) q18) q54) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q9 _ q53 _ q55 q84 q56 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q85 :);
        have q87 := (Transfer.tr_eq _ _ (run u q53) _ _ _ q86 (@Rep.reidx _ q9 _ c q19 q20 q54) :); (Transfer.tr_and _ _ _ _ q60 q87 :) :); have q89 := (Transfer.tr_ex q9 _ (fun c' => c' ∈ g ∧ run u c' = c) (fun i c' => c' ∈ q13
        (q18.run i) ∧ Alphabet.Op.claim (q6 (q12.run (q18.run i))) c' = q19 i) (@Transfer.Prog.rep_readType _ _ _ _ _ q46) q88 :); have q92 := (fun (q90 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run (q18.run q90)))) (q6 (q12.run
        (q18.run q90))) (q13 (q18.run q90)) (q19 q90) :); have q93 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q52 q89) q92 :); (Transfer.doneBase q18.stage _ q93 :) :); (Transfer.discharge _ _ q9 _ _ q17 q94 :) :);
        (Transfer.discharge _ _ q15 _ _ q11 q95 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q96 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q98 :)
      exact Transfer.doneClose _ _ q100); clear s u mem_load c g; intro s u g c); exact Finset.mem_image

theorem run_mem {g} {c} (h : c ∈ g) : u.run c ∈ u ▷ g := u.mem_load.mpr ⟨_,h,rfl⟩

@[simp] theorem load_bot : u ▷ ⊥ = ⊥ := by (suffices q0 : ∀ {x3 : Alphabet}, ∀ (x4 : Alphabet.Op x3), @Eq (Finset (Alphabet.Claim x3)) (Alphabet.Op.load x4 ∅) ∅ from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q18 := HFinset (claims s)
                                               have q28 := fun (q7 : ShelfModel.Stage) => have q26 := (fun (q8 : ShelfModel.Sample → Alphabet) (q9 : Rep q7 s q8) => have q24 := (fun (q10 : Reidx q7)
                                                 (q11 : (i : ShelfModel.Sample) → Alphabet.Op (q8 (q10.run i))) (q12 : Rep q10.stage u q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                                                 (claims s) _ (fun i => Alphabet.Claim (q8 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                 (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q7 _ _ s q8 q9 q10))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q13 :); have q23 := (fun
                                                 (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q8 (q10.run (q15.run i))))) (q17 : Rep q15.stage (I := q18) (α := fun (i : ShelfModel.Sample) => Finset
                                                 (Alphabet.Claim (q8 (q10.run (q15.run i))))) ⊥ q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q8 (q10.run (q15.run i)))
                                                 (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q9 q10) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q11 (q15.run i)) q19
                                                 (Rep.reidx q12 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ ⊥ _ q16 q20 q17 :); have q22 := (Transfer.Prog.fits _ (fun ρ =>
                                                 Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) _ q18 _ q21 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                 (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q19))) :); (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.discharge _ _ q18 _ _ q14 q23 :) :);
                                                 (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ s _ q8 (@Transfer.Prog.models_empty q7) q9)) q24 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Alphabet) q26 :)
                                               have q29 := @HFinset.instEmptyCollectionEl._proof_1 (claims s)
                                               have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q39 := (fun (q4 : Reidx q1)
                                                 (q5 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q4.run i))) (q6 : Rep q4.stage u q5) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                                                 (claims s) _ (fun i => Alphabet.Claim (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
                                                 (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ s q2 q3 q4))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i))
                                                 (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ q5 q31 q6 :);
                                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ ⊥ _ (fun i => ∅) q32 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q30) :);
                                                 have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q33 :); have q35 := (Transfer.tr_eq _ _ (load u ⊥) _ _ _ q34 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q30) :);
                                                 have q37 := (fun (q36 : ShelfModel.Sample) => @q0 (q2 (q4.run q36)) (q5 q36) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q35 q37) :) :); (Transfer.discharge _ _ (ops s) _ _
                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q41 :)
                                               exact Transfer.doneClose _ _ q43); clear s u load_bot; intro s u); exact Finset.image_empty ..

@[simp] theorem load_sup (g h) : u ▷ (g ⊔ h) = u ▷ g ⊔ u ▷ h := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : Alphabet.Op x5), ∀ (x7 : Finset (Alphabet.Claim x5)), ∀ (x8 : Finset (Alphabet.Claim x5)), @Eq (Finset (Alphabet.Claim x5)) (Alphabet.Op.load x6 (x7 ∪ x8))
     (Alphabet.Op.load x6 x7 ∪ Alphabet.Op.load x6 x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q8 := ops s
      let q9 := GermKit.U.standard (Type 1)
      let q10 := claims s
      let q16 := HFinset q10
      let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) u
      have q47 := fun (q24 : ShelfModel.Stage) => have q45 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q24 s q25) => have q43 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Alphabet.Op (q25 (q27.run i)))
        (q29 : Rep q27.stage u q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q25 (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx q24 q4 _ s q25 q26 q27))) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q30 :); have q42 := (fun
        (q32 : Reidx q27.stage) (q33 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q25 (q27.run (q32.run i))))) (q34 : Rep q32.stage (g ⊔ h) q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q25
        (q27.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q26 q27) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q28 (q32.run i)) q35
        (Rep.reidx q29 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ (g ⊔ h) _ q33 q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim
        (q25 (q27.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q35) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q38 :);
        have q41 := (@Transfer.Prog.fits q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 q40 (g ⊔ h)) q16 (fun i => ⟨⟨⟨PUnit.unit, q25 (q27.run (q32.run i))⟩, q28 (q32.run i)⟩, q33 i⟩) q37 q39 :);
        (Transfer.doneBase q32.stage _ q41 :) :); (Transfer.discharge _ _ q16 _ _ q31 q42 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ q4 _ s _ q25
        (@Transfer.Prog.models_empty q24) q26)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Alphabet) q45 :)
      have q56 := @HFinset.instUnionEl._proof_1 q10 (load u g) (load u h)
      have q79 := fun (q57 : ShelfModel.Stage) => have q77 := (fun (q58 : ShelfModel.Sample → Alphabet) (q59 : Rep q57 s q58) => have q75 := (fun (q60 : Reidx q57) (q61 : (i : ShelfModel.Sample) → Alphabet.Op (q58 (q60.run i)))
        (q62 : Rep q60.stage u q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q58 (q60.run i))) (@Transfer.Prog.models_empty q60.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx q57 q4 _ s q58 q59 q60))) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q63 :); have q74 := (fun
        (q65 : Reidx q60.stage) (q66 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q58 (q60.run (q65.run i))))) (q67 : Rep q65.stage g q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q58
        (q60.run (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q59 q60) q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q61 (q65.run i)) q68
        (Rep.reidx q62 q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ g _ q66 q69 q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q58
        (q60.run (q65.run i)))) (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q68) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q65.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 q40 g) q16 (fun i => ⟨⟨⟨PUnit.unit, q58 (q60.run (q65.run i))⟩, q61 (q65.run i)⟩, q66 i⟩) q70 q72 :);
        (Transfer.doneBase q65.stage _ q73 :) :); (Transfer.discharge _ _ q16 _ _ q64 q74 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q57 _ _ _ _ (@Transfer.Prog.models_push q57 (PUnit.{1}) _ q4 _ s _ q58
        (@Transfer.Prog.models_empty q57) q59)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 2) Alphabet) q77 :)
      let q81 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q9 Transfer.Prog.empty q10
      have q105 := fun (q83 : ShelfModel.Stage) => have q103 := (fun (q84 : ShelfModel.Sample → Alphabet) (q85 : Rep q83 s q84) => have q101 := (fun (q86 : Reidx q83) (q87 : (i : ShelfModel.Sample) → Alphabet.Op (q84 (q86.run i)))
        (q88 : Rep q86.stage u q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q84 (q86.run i))) (@Transfer.Prog.models_empty q86.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx q83 q4 _ s q84 q85 q86))) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q89 :); have q100 := (fun
        (q91 : Reidx q86.stage) (q92 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q84 (q86.run (q91.run i))))) (q93 : Rep q91.stage h q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q84
        (q86.run (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q85 q86) q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q87 (q91.run i)) q94
        (Rep.reidx q88 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ h _ q92 q95 q93 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q84
        (q86.run (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q94) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q91.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 q40 h) q16 (fun i => ⟨⟨⟨PUnit.unit, q84 (q86.run (q91.run i))⟩, q87 (q91.run i)⟩, q92 i⟩) q96 q98 :);
        (Transfer.doneBase q91.stage _ q99 :) :); (Transfer.discharge _ _ q16 _ _ q90 q100 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q83 _ _ _ _ (@Transfer.Prog.models_push q83 (PUnit.{1}) _ q4 _ s _ q84
        (@Transfer.Prog.models_empty q83) q85)) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 2) Alphabet) q103 :)
      have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q116 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q5.run i)))
        (q7 : Rep q5.stage u q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ s q2 q3 q5))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q115 := (fun
        (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q5.run (q13.run i))))) (q15 : Rep q13.stage g q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run
        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q2 (q5.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q19 :); have q114 := (fun
        (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q5.run (q13.run (q21.run i)))))) (q23 : Rep q21.stage h q22) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i =>
        Alphabet.Claim (q2 (q5.run (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q21.stage)
        (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q5) q13) q21))) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q16 _ g _ (fun i => q14 (q21.run i)) q48 (@Rep.reidx _ q16 _ g q14 q15 q21) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q16 _ h _ q22 q49 q23 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q10 g h) _ q50 :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q13.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Op ρ.2) q8 _ u _ (fun i => q6 (q13.run (q21.run i))) q52 (Rep.reidx (Rep.reidx q7 q13) q21) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ (g ⊔ h) _ (fun i => q14
        (q21.run i) ∪ q22 i) q53 q51 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q54 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _
        (@Transfer.Prog.models_push _ _ _ q16 q40 g _ _ q53 (@Rep.reidx _ q16 _ g q14 q15 q21)) :); have q82 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q16 q81 (load u g) (fun i =>
        ⟨PUnit.unit, Alphabet.Claim (q2 (q5.run (q13.run (q21.run i))))⟩) (fun i => Alphabet.Op.load (q6 (q13.run (q21.run i))) (q14 (q21.run i))) q48 q80 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q16 _ h _ q22 q53 q23 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q105) _ q106 :); have q108 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q16 q81 (load u g)) (load u h) (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (q2 (q5.run
        (q13.run (q21.run i))))⟩, Alphabet.Op.load (q6 (q13.run (q21.run i))) (q14 (q21.run i))⟩) (fun i => Alphabet.Op.load (q6 (q13.run (q21.run i))) (q22 i)) q82 q107 :); have q109 := (Transfer.tr_eq _ _ (load u (g ⊔ h)) _ _ _ q55
        (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q108) :); have q112 := (fun (q110 : ShelfModel.Sample) => @q0 (q2 (q5.run (q13.run (q21.run q110)))) (q6 (q13.run (q21.run q110))) (q14 (q21.run q110)) (q22 q110) :);
        (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q109 q112) :) :); (Transfer.discharge _ _ q16 _ _ q20 q114 :) :); (Transfer.discharge _ _ q16 _ _ q12 q115 :) :); (Transfer.discharge _ _ q8 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q118 :)
      exact Transfer.doneClose _ _ q120); clear s u load_sup g h; intro s u g h); exact Finset.image_union ..

@[simp] theorem load_only (c) : u ▷ {c} = {u.run c} := by (suffices q0 : ∀ {x4 : Alphabet}, ∀ (x5 : Alphabet.Op x4), ∀ (x6 : Alphabet.Claim x4), @Eq (Finset (Alphabet.Claim x4)) (Alphabet.Op.load x5 {x6}) ({Alphabet.Op.claim x5 x6}) from
                                                             (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              let q10 := claims s
                                                              let q22 := HFinset q10
                                                              let q23 : (Guard s) := {c}
                                                              let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                                (fixed Alphabet) Transfer.Prog.empty s) u
                                                              have q36 := fun (q11 : ShelfModel.Stage) => have q34 := (fun (q12 : ShelfModel.Sample → Alphabet) (q13 : Rep q11 s q12) => have q32 := (fun (q14 : Reidx q11)
                                                                (q15 : (i : ShelfModel.Sample) → Alphabet.Op (q12 (q14.run i))) (q16 : Rep q14.stage u q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                                                (Type 1)) _ q10 _ (fun i => Alphabet.Claim (q12 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q11 _ _ s q12 q13 q14))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Finset ρ.2) _ _ q17 :); have q31 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q12 (q14.run (q19.run i))))) (q21 : Rep q19.stage
                                                                (α := fun (i : ShelfModel.Sample) => Finset (Alphabet.Claim (q12 (q14.run (q19.run i))))) q23 q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                (fixed Alphabet) _ s _ (fun i => q12 (q14.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q13 q14) q19) :);
                                                                have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q15 (q19.run i)) q24 (Rep.reidx q16 q19) :);
                                                                have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q22 _ q23 _ q20 q25 q21 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                                (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (q12 (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
                                                                (@Transfer.Prog.rep_readType _ _ _ _ _ q24) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q27 :); have q30 := (@Transfer.Prog.fits q19.stage
                                                                ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2)
                                                                (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q22 q29 q23) q22 (fun i => ⟨⟨⟨PUnit.unit, q12 (q14.run
                                                                (q19.run i))⟩, q15 (q19.run i)⟩, q20 i⟩) q26 q28 :); (Transfer.doneBase q19.stage _ q30 :) :); (Transfer.discharge _ _ q22 _ _ q18 q31 :) :); (Transfer.discharge _ _
                                                                (ops s) _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ s _ q12 (@Transfer.Prog.models_empty q11) q13)) q32 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Alphabet) q34 :)
                                                              have q64 := fun (q44 : ShelfModel.Stage) => have q62 := (fun (q45 : ShelfModel.Sample → Alphabet) (q46 : Rep q44 s q45) => have q60 := (fun (q47 : Reidx q44)
                                                                (q48 : (i : ShelfModel.Sample) → Alphabet.Op (q45 (q47.run i))) (q49 : Rep q47.stage u q48) => have q58 := (fun (q50 : Reidx q47.stage)
                                                                (q51 : (i : ShelfModel.Sample) → Alphabet.Claim (q45 (q47.run (q50.run i)))) (q52 : Rep q50.stage c q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                                (fixed Alphabet) _ s _ (fun i => q45 (q47.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q46 q47) q50) :);
                                                                have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q48 (q50.run i)) q53 (Rep.reidx q49 q50) :);
                                                                have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q10 _ c _ q51 q54 q52 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Alphabet.Claim ρ.2) _ _ q53 :); have q57 := (@Transfer.Prog.fits q50.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Alphabet.Claim ρ.1.2) (fun ρ =>
                                                                Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Op.claim ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ =>
                                                                Alphabet.Claim ρ.1.2) q10 q29 c) q10 (fun i => ⟨⟨⟨PUnit.unit, q45 (q47.run (q50.run i))⟩, q48 (q50.run i)⟩, q51 i⟩) q55 q56 :); (Transfer.doneBase q50.stage _ q57 :) :);
                                                                (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                                                                (@Rep.reidx q44 _ _ s q45 q46 q47))) q58 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q44 _ _ _ _ (@Transfer.Prog.models_push q44
                                                                (PUnit.{1}) _ _ _ s _ q45 (@Transfer.Prog.models_empty q44) q46)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 2) Alphabet) q62 :)
                                                              have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q75 := (fun (q4 : Reidx q1)
                                                                (q5 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q4.run i))) (q6 : Rep q4.stage u q5) => have q73 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Alphabet.Claim
                                                                (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage c q8) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q7.run i)))
                                                                (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q5
                                                                (q7.run i)) q37 (Rep.reidx q6 q7) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (q2 (q4.run
                                                                (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q37) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                ρ.2) q10 _ c _ q8 q39 q9 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q10 c) _ q40 :); have q42 := (@Transfer.Prog.models_push q7.stage
                                                                ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q22 q29 q23 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩)
                                                                (fun i => {q8 i}) q38 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q42 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Alphabet.Claim ρ.1.2) q10 _ c _ q8 q38 q9 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q65 :);
                                                                have q67 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
                                                                (Type 1)) Transfer.Prog.empty q10) (run u c) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q4.run (q7.run i)))⟩) (fun i => Alphabet.Op.claim (q5 (q7.run i)) (q8 i)) q39 q66 :);
                                                                have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q10 (run u c)) _ q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                                (q7.run q69))) (q5 (q7.run q69)) (q8 q69) :); have q72 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (load u q23) _ _ _ q43 q68) q71 :); (Transfer.doneBase q7.stage _ q72 :) :);
                                                                (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
                                                                (@Rep.reidx q1 _ _ s q2 q3 q4))) q73 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                                (@Transfer.Prog.models_empty q1) q3)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q77 :)
                                                              exact Transfer.doneClose _ _ q79); clear s u load_only c; intro s u c); exact Finset.image_singleton ..

@[simp] theorem mul_load (g) : (u * v) ▷ g = u ▷ v ▷ g := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : Alphabet.Op x5), ∀ (x7 : Alphabet.Op x5), ∀ (x8 : Finset (Alphabet.Claim x5)), @Eq (Finset (Alphabet.Claim x5)) (Alphabet.Op.load (fun a => AddMonoidHom.comp (x6 a) (x7 a)) x8)
     (Alphabet.Op.load x6 (Alphabet.Op.load x7 x8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q8 := ops s
      let q19 := HFinset (claims s)
      have q40 := fun (q20 : ShelfModel.Stage) => have q38 := (fun (q21 : ShelfModel.Sample → Alphabet) (q22 : Rep q20 s q21) => have q36 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → Alphabet.Op (q21 (q23.run i)))
        (q25 : Rep q23.stage (u * v) q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q21 (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx q20 q4 _ s q21 q22 q23))) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q26 :); have q35 := (fun (q28 : Reidx q23.stage) (q29 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q21 (q23.run (q28.run i))))) (q30 : Rep q28.stage g q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q21 (q23.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q22 q23) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ (u * v) _ (fun i => q24
        (q28.run i)) q31 (Rep.reidx q25 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ q29 q32 q30 :); have q34 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ =>
        Alphabet.Op.load ρ.1.2 ρ.2) _ q19 _ q33 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q31))) :);
        (Transfer.doneBase q28.stage _ q34 :) :); (Transfer.discharge _ _ q19 _ _ q27 q35 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ q4 _ s _ q21
        (@Transfer.Prog.models_empty q20) q22)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Alphabet) q38 :)
      have q68 := fun (q48 : ShelfModel.Stage) => have q66 := (fun (q49 : ShelfModel.Sample → Alphabet) (q50 : Rep q48 s q49) => have q64 := (fun (q51 : Reidx q48) (q52 : (i : ShelfModel.Sample) → Alphabet.Op (q49 (q51.run i)))
        (q53 : Rep q51.stage u q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q49 (q51.run i))) (@Transfer.Prog.models_empty q51.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx q48 q4 _ s q49 q50 q51))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q54 :); have q63 := (fun (q56 : Reidx q51.stage) (q57 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q49 (q51.run (q56.run i))))) (q58 : Rep q56.stage (load v g) q57) => have q59 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q4 _ s _ (fun i => q49 (q51.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q50 q51) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i =>
        q52 (q56.run i)) q59 (Rep.reidx q53 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ (load v g) _ q57 q60 q58 :); have q62 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2)
        (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) _ q19 _ q61 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q59))) :);
        (Transfer.doneBase q56.stage _ q62 :) :); (Transfer.discharge _ _ q19 _ _ q55 q63 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q48 _ _ _ _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ q4 _ s _ q49
        (@Transfer.Prog.models_empty q48) q50)) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 2) Alphabet) q66 :)
      have q89 := fun (q69 : ShelfModel.Stage) => have q87 := (fun (q70 : ShelfModel.Sample → Alphabet) (q71 : Rep q69 s q70) => have q85 := (fun (q72 : Reidx q69) (q73 : (i : ShelfModel.Sample) → Alphabet.Op (q70 (q72.run i)))
        (q74 : Rep q72.stage v q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q70 (q72.run i))) (@Transfer.Prog.models_empty q72.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx q69 q4 _ s q70 q71 q72))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q75 :); have q84 := (fun (q77 : Reidx q72.stage) (q78 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q70 (q72.run (q77.run i))))) (q79 : Rep q77.stage g q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q70 (q72.run (q77.run i))) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx (Rep.reidx q71 q72) q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ v _ (fun i => q73
        (q77.run i)) q80 (Rep.reidx q74 q77) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ q78 q81 q79 :); have q83 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ =>
        Alphabet.Op.load ρ.1.2 ρ.2) _ q19 _ q82 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q80))) :);
        (Transfer.doneBase q77.stage _ q83 :) :); (Transfer.discharge _ _ q19 _ _ q76 q84 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q69 _ _ _ _ (@Transfer.Prog.models_push q69 (PUnit.{1}) _ q4 _ s _ q70
        (@Transfer.Prog.models_empty q69) q71)) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 2) Alphabet) q87 :)
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q103 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q5.run i)))
        (q7 : Rep q5.stage u q6) => have q101 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage v q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 (q5.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q13 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q14 :); have q100 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q5.run (q9.run (q16.run i))))))
        (q18 : Rep q16.stage g q17) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q9) q16) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ u _ (fun i => q6 (q9.run (q16.run i))) q41 (Rep.reidx (Rep.reidx q7 q9) q16) :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Op ρ.1.2) q8 _ v _ (fun i => q10 (q16.run i)) q42 (Rep.reidx q11 q16) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulOp._proof_1 s u v) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Op ρ.2) q8 _ (u * v) _ (fun i a => AddMonoidHom.comp (q6 (q9.run (q16.run i)) a) (q10 (q16.run i) a)) q41 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ q17 q45 q18 :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q46 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q8 _ v _ (fun i => q10 (q16.run i)) q41 (Rep.reidx q11 q16) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 _ g _ q17 q90 q18 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q91 :);
        have q93 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) u) (load v g) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q16.run i)))⟩, q6 (q9.run (q16.run i))⟩) (fun i => Alphabet.Op.load (q10 (q16.run i))
        (q17 i)) q42 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q93 :); have q95 := (Transfer.tr_eq _ _ (load (u * v) g) (load u (load v g)) _ _ q47 q94 :); have q98 := (fun
        (q96 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run (q16.run q96)))) (q6 (q9.run (q16.run q96))) (q10 (q16.run q96)) (q17 q96) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q95 q98) :) :);
        (Transfer.discharge _ _ q19 _ _ q15 q100 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ s q2 q3 q5))) q101 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q105 :)
      exact Transfer.doneClose _ _ q107); clear s u v mul_load g; intro s u v g)
  unfold Alphabet.Op.load; rw [Finset.image_image]; rfl

@[simp] theorem one_load (g : Guard s) : (1 : Op s) ▷ g = g := by
  (suffices q0 : ∀ {x3 : Alphabet}, ∀ (x4 : Finset (Alphabet.Claim x3)), @Eq (Finset (Alphabet.Claim x3)) (Alphabet.Op.load (fun x => AddMonoidHom.id (Alphabet.Expr x3 x)) x4) x4 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := HFinset (claims s)
      have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Alphabet) (q14 : Rep q12 s q13) => have q28 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Alphabet.Op (q13 (q15.run i)))
        (q17 : @Rep q15.stage (ops s) (fun i => Alphabet.Op (q13 (q15.run i))) 1 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q13 (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q12 _ _ s q13 q14 q15))) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q18 :); have q27 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q13 (q15.run (q20.run i)))))
        (q22 : Rep q20.stage g q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q13 (q15.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q14 q15) q20) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ 1 _ (fun i => q16 (q20.run i)) q23 (Rep.reidx q17 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q11 _ g _ q21 q24 q22 :); have q26 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) _ q11 _ q25 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q23))) :); (Transfer.doneBase q20.stage _ q26 :) :); (Transfer.discharge _ _ q11 _ _ q19 q27 :) :);
        (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ s _ q13 (@Transfer.Prog.models_empty q12) q14)) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Alphabet) q30 :)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _
        (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q41 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Claim (q2 (q8.run i)))) (q10 : Rep q8.stage g q9) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneOp._proof_1 s) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ 1 _ (fun i x => AddMonoidHom.id (Alphabet.Expr (q2
        (q8.run i)) x)) q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q11 _ g _ q9 q35 q10 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q36 :);
        have q39 := (fun (q38 : ShelfModel.Sample) => @q0 (q2 (q8.run q38)) (q9 q38) :); have q40 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (load 1 g) _ _ _ q37 q10) q39 :); (Transfer.doneBase q8.stage _ q40 :) :);
        (Transfer.discharge _ _ q11 _ _ q7 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q42 :)
      exact Transfer.doneClose _ _ q44); clear s one_load g; intro s g); exact Finset.image_id

end Op

namespace Op
variable {u v : Op s} {g h : Guard s}

theorem load_mono (l : g ≤ h) : u ▷ g ≤ u ▷ h := by
  apply sup_eq_right.mp
  rw [← load_sup, sup_eq_right.mpr l]

theorem load_congr (e : ∀ c ∈ g, u.run c = v.run c) : u ▷ g = v ▷ g := by
  (suffices q0 : ∀ {x6 : Alphabet}, ∀ {x7 : Finset (Alphabet.Claim x6)}, ∀ {x8 : Alphabet.Op x6}, ∀ {x9 : Alphabet.Op x6}, (∀ c ∈ x7, Alphabet.Op.claim x8 c = Alphabet.Op.claim x9 c) → @Eq (Finset (Alphabet.Claim x6))
     (Alphabet.Op.load x8 x7) (Alphabet.Op.load x9 x7) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q5 := claims s
      let q13 := HFinset q5
      let q17 := ops s
      have q109 := fun (q87 : ShelfModel.Stage) => have q107 := (fun (q88 : ShelfModel.Sample → Alphabet) (q89 : Rep q87 s q88) => have q105 := (fun (q90 : Reidx q87) (q91 : (i : ShelfModel.Sample) → Alphabet.Op (q88 (q90.run i)))
        (q92 : Rep q90.stage u q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Alphabet.Claim (q88 (q90.run i))) (@Transfer.Prog.models_empty q90.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx q87 q4 _ s q88 q89 q90))) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q93 :); have q104 := (fun (q95 : Reidx q90.stage) (q96 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q88 (q90.run (q95.run i))))) (q97 : Rep q95.stage g q96) => have q98 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q4 _ s _ (fun i => q88 (q90.run (q95.run i))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q89 q90) q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ u _
        (fun i => q91 (q95.run i)) q98 (Rep.reidx q92 q95) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q13 _ g _ q96 q99 q97 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Alphabet.Claim (q88 (q90.run (q95.run i)))) (@Transfer.Prog.models_empty q95.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q101 :); have q103 := (@Transfer.Prog.fits q95.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) u) g) q13 (fun i => ⟨⟨⟨PUnit.unit, q88 (q90.run (q95.run i))⟩, q91 (q95.run i)⟩, q96 i⟩) q100 q102 :); (Transfer.doneBase q95.stage _ q103 :) :);
        (Transfer.discharge _ _ q13 _ _ q94 q104 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType q87 _ _ _ _ (@Transfer.Prog.models_push q87 (PUnit.{1}) _ q4 _ s _ q88 (@Transfer.Prog.models_empty q87) q89)) q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 2) Alphabet) q107 :)
      have q138 := fun (q116 : ShelfModel.Stage) => have q136 := (fun (q117 : ShelfModel.Sample → Alphabet) (q118 : Rep q116 s q117) => have q134 := (fun (q119 : Reidx q116) (q120 : (i : ShelfModel.Sample) → Alphabet.Op (q117 (q119.run i)))
        (q121 : Rep q119.stage v q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Alphabet.Claim (q117 (q119.run i))) (@Transfer.Prog.models_empty q119.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx q116 q4 _ s q117 q118 q119))) :); have q123 := (Transfer.Prog.rep_readType _
        (fun ρ => Finset ρ.2) _ _ q122 :); have q133 := (fun (q124 : Reidx q119.stage) (q125 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q117 (q119.run (q124.run i))))) (q126 : Rep q124.stage g q125) =>
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q117 (q119.run (q124.run i))) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx (Rep.reidx q118 q119) q124) :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ v _ (fun i => q120 (q124.run i)) q127 (Rep.reidx q121 q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q13 _ g _ q125 q128 q126 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Alphabet.Claim (q117 (q119.run (q124.run i))))
        (@Transfer.Prog.models_empty q124.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q127) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q130 :); have q132 := (@Transfer.Prog.fits q124.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) q4 Transfer.Prog.empty s) v) g) q13 (fun i => ⟨⟨⟨PUnit.unit, q117 (q119.run (q124.run i))⟩, q120 (q124.run i)⟩, q125 i⟩) q129 q131 :); (Transfer.doneBase q124.stage _ q132 :) :);
        (Transfer.discharge _ _ q13 _ _ q123 q133 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType q116 _ _ _ _ (@Transfer.Prog.models_push q116 (PUnit.{1}) _ q4 _ s _ q117
        (@Transfer.Prog.models_empty q116) q118)) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 2) Alphabet) q136 :)
      have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Alphabet.Claim (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q147 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q10.run i))))
        (q12 : Rep q10.stage g q11) => have q145 := (fun (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q10.run (q14.run i)))) (q16 : Rep q14.stage u q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Op ρ.2) _ _ q18 :); have q144 := (fun
        (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q10.run (q14.run (q20.run i))))) (q22 : Rep q20.stage v q21) => have q83 := (fun (q23 : Obj.El q5) (q24 : Reidx q20.stage)
        (q25 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q10.run (q14.run (q20.run (q24.run i)))))) (q26 : Rep q24.stage q23 q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q14) q20) q24 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q10.run (q14.run (q20.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Claim ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q5 _ (fun i => Alphabet.Claim (q2 (q10.run (q14.run (q20.run (q24.run i))))))
        (@Transfer.Prog.models_empty q24.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q13 _ g _ (fun i => q11 (q14.run (q20.run (q24.run i)))) q30 (@Rep.reidx _ q13 _ g _ (@Rep.reidx _ q13 _ g _
        (@Rep.reidx _ q13 _ g q11 q12 q14) q20) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q5 _ q23 _ q25 q31 q26 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q32 :); have q54 := (fun
        (q34 : ShelfModel.Stage) => have q52 := (fun (q35 : ShelfModel.Sample → Alphabet) (q36 : Rep q34 s q35) => have q50 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → Alphabet.Op (q35 (q37.run i)))
        (q39 : Rep q37.stage u q38) => have q48 := (fun (q40 : Reidx q37.stage) (q41 : (i : ShelfModel.Sample) → Alphabet.Claim (q35 (q37.run (q40.run i)))) (q42 : Rep q40.stage q23 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q35 (q37.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q36 q37) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ u _ (fun i => q38
        (q40.run i)) q43 (Rep.reidx q39 q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q5 _ q23 _ q41 q44 q42 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q43 :);
        have q47 := (@Transfer.Prog.fits q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Op.claim ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Alphabet.Claim ρ.1.2) q5 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) q4 Transfer.Prog.empty s) u) q23) q5 (fun i => ⟨⟨⟨PUnit.unit, q35 (q37.run (q40.run i))⟩, q38 (q40.run i)⟩, q41 i⟩) q45 q46 :); (Transfer.doneBase q40.stage _ q47 :) :); (Transfer.discharge _ _ q5 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q34 q4 _ s q35 q36 q37))) q48 :) :); (Transfer.discharge _ _ q17 _ _
        (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q4 _ s _ q35 (@Transfer.Prog.models_empty q34) q36)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34
        (Type 2) Alphabet) q52 :) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ u _ (fun i => q15 (q20.run (q24.run i))) q28 (@Rep.reidx _ q17 _ u _ (@Rep.reidx _ q17 _ u q15 q16 q20) q24) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q5 _ q23 _ q25 q55 q26 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q56 :); have q78 := (fun (q58 : ShelfModel.Stage) =>
        have q76 := (fun (q59 : ShelfModel.Sample → Alphabet) (q60 : Rep q58 s q59) => have q74 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → Alphabet.Op (q59 (q61.run i))) (q63 : Rep q61.stage v q62) => have q72 := (fun
        (q64 : Reidx q61.stage) (q65 : (i : ShelfModel.Sample) → Alphabet.Claim (q59 (q61.run (q64.run i)))) (q66 : Rep q64.stage q23 q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q59 (q61.run
        (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q60 q61) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ v _ (fun i => q62 (q64.run i)) q67 (Rep.reidx q63 q64) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q5 _ q23 _ q65 q68 q66 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q67 :); have q71 := (@Transfer.Prog.fits q64.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Op.claim ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2)
        (fun ρ => Alphabet.Claim ρ.1.2) q5 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) v) q23) q5 (fun i => ⟨⟨⟨PUnit.unit, q59
        (q61.run (q64.run i))⟩, q62 (q64.run i)⟩, q65 i⟩) q69 q70 :); (Transfer.doneBase q64.stage _ q71 :) :); (Transfer.discharge _ _ q5 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q58 q4 _ s q59 q60 q61))) q72 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ q4 _ s _ q59
        (@Transfer.Prog.models_empty q58) q60)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 2) Alphabet) q76 :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ v _ (fun i => q21
        (q24.run i)) q28 (@Rep.reidx _ q17 _ v q21 q22 q24) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q5 _ q23 _ q25 q79 q26 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q78) _ q80 :); have q82 := (Transfer.tr_eq _ _ (run u q23) (run v q23) _ _ q57 q81 :); (Transfer.tr_arrow _ _ _ _ q33 q82 :) :); have q84 := (Transfer.tr_all q5 _ (fun c => c ∈ g → run u c = run v c)
        (fun i c => c ∈ q11 (q14.run (q20.run i)) → Alphabet.Op.claim (q15 (q20.run i)) c = Alphabet.Op.claim (q21 i) c) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q10) q14) q20))) q83 :); have q143 := (fun (q85 : Reidx q20.stage) (q86 : ∀ (i : ShelfModel.Sample), ∀ c ∈ q11 (q14.run (q20.run
        (q85.run i))), Alphabet.Op.claim (q15 (q20.run (q85.run i))) c = Alphabet.Op.claim (q21 (q85.run i)) c) => have q110 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q14) q20) q85 :); have q111 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q10.run (q14.run (q20.run (q85.run i))))) (@Transfer.Prog.models_empty q85.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) q17 _ u _ (fun i => q15
        (q20.run (q85.run i))) q111 (Rep.reidx (Rep.reidx q16 q20) q85) :); have q113 := (Rep.reidx (@Rep.reidx _ q13 _ g _ (@Rep.reidx _ q13 _ g q11 q12 q14) q20) q85 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q13 _ g _ (fun i => q11 (q14.run (q20.run (q85.run i)))) q112 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q109) _ q114 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q138) _ (@Transfer.Prog.models_push _ _ _ q13 _ g _ _ (@Transfer.Prog.models_push _ _ _ q17 _ v _ _ q111 (@Rep.reidx _ q17 _ v q21 q22 q85)) q113) :); have q140 := (Transfer.tr_eq _ _ (load u g)
        (load v g) _ _ q115 q139 :); have q142 := (Transfer.finish _ _ q140 (fun (q141 : ShelfModel.Sample) => q0 (q86 q141)) :); (Transfer.doneBase q85.stage _ q142 :) :); (Transfer.dischargeProof _ _ _ e _ q84 q143 :) :);
        (Transfer.discharge _ _ q17 _ _ q19 q144 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ s q2 q3 q10))) q145 :) :); (Transfer.discharge _ _ q13 _ _ q9 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q148 :)
      exact Transfer.doneClose _ _ q150); clear s u v g load_congr e; intro s g u v e); exact Finset.image_congr e
end Op

def Claim.shift (c : Claim s) (d : ℝˢ) : Claim s := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Alphabet.Claim (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Claim (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Alphabet.Claim.shift (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Claim (delta% (delta% ρ.1).2)) (claims s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
  ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) c) (claims s) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q16 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q4.run i))) (q6 : Rep q4.stage c q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                           (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q9 :);
                                                           have q14 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q9 q8 :);
                                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) (claims s) _ c _ q5 q10 q6 :); have q13 := (@Transfer.Prog.fits q4.stage
                                                           ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Claim.shift ρ.1.2 ρ.2) (Transfer.Prog.push
                                                           ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Claim ρ.1.2) (claims s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ)
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) c) (claims s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q7 i⟩, q5 i⟩) q11 q12 :);
                                                           (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q14 :) :); (Transfer.discharge _ _ (claims s) _ _
                                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q18 :)
                                                         exact Transfer.doneClose _ _ q20))
def Guard.shift (g : Guard s) (d : ℝˢ) : Guard s := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim (delta% (delta% ρ.1).2))) (fun ρ => Alphabet.Guard (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Alphabet.Guard.shift (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim (delta% (delta% ρ.1).2))) (HFinset (claims s)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) g) (HFinset (claims s)) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 d q2) => have q19 := (fun (q4 : ShelfModel.Sample → Alphabet)
                                                           (q5 : Rep q1 s q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                           have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                                                           (claims s) _ (fun i => Alphabet.Claim (q4 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :); have q17 := (fun
                                                           (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q4 (q10.run i)))) (q12 : Rep q10.stage g q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet) (fixed Alphabet) _ s _ (fun i => q4 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                           (fixed ℝ) _ d _ (fun i => q2 (q10.run i)) q13 (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (HFinset
                                                           (claims s)) _ g _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) _ (HFinset (claims s)) _ q15
                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage)
                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ q13))) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q9 q17 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :)
                                                         exact Transfer.doneClose _ _ q23))

@[simp] theorem shift_see (r : Sensor a) (d x) (e : ℝˢ) :
    (see r d x).shift e = see r (d + e) x := by (suffices q0 : ∀ {s : Alphabet} (e : ℝ) {a : s.Target} (r : s.Sensor a) (d : ℝ)
                                                   (x : Alphabet.Expr s a), Alphabet.Claim.shift e { target := a, sensor := r, offset := d, expr := x } = { target := a, sensor := r, offset := d + e, expr := x } from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed Alphabet
                                                    let q7 := fixed ℝ
                                                    let q11 := targets s
                                                    let q18 := sensors a
                                                    let q27 := exprs a
                                                    let q34 := claims s
                                                    let q35 := see r d x
                                                    let q42 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s
                                                    let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q7 q42 e
                                                    have q51 := fun (q28 : ShelfModel.Stage) => have q49 := (fun (q29 : ShelfModel.Sample → Alphabet) (q30 : Rep q28 s q29) => have q47 := (fun (q31 : Reidx q28)
                                                      (q32 : (i : ShelfModel.Sample) → Alphabet.Claim (q29 (q31.run i))) (q33 : Rep q31.stage q35 q32) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q29
                                                      (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q38 :); have q45 := (fun
                                                      (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q31.stage e q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ e _ q36 q38 q37 :); have q40 := (Transfer.Prog.models_push _
                                                      (fun ρ => Alphabet.Claim ρ.1.2) q34 _ q35 _ q32 q39 q33 :); have q44 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Alphabet.Claim ρ.1.2) (fun ρ =>
                                                      Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Claim.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Claim ρ.1.2) q34 q43 q35) q34 (fun i =>
                                                      ⟨⟨⟨PUnit.unit, q29 (q31.run i)⟩, q36 i⟩, q32 i⟩) q40 q41 :); (Transfer.doneBase q31.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℝ) q45 :) :);
                                                      (Transfer.discharge _ _ q34 _ _ (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ q4 _ s _ q29 (@Transfer.Prog.models_empty q28) q30)) q47 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Alphabet) q49 :)
                                                    let q83 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                      ρ.2.Target) q11 q42 a) r
                                                    have q92 := fun (q54 : ShelfModel.Stage) => have q90 := (fun (q55 : ShelfModel.Sample → Alphabet) (q56 : Rep q54 s q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Alphabet) q4 _ s _ q55 (@Transfer.Prog.models_empty q54) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q57 :); have q89 := (fun (q59 : Reidx q54)
                                                      (q60 : (i : ShelfModel.Sample) → (q55 (q59.run i)).Target) (q61 : Rep q59.stage a q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q55 (q59.run i))
                                                      (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q56 q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ q60 q62 q61 :);
                                                      have q64 := (@Transfer.Prog.rep_readType q59.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                      ρ.2.Target) q11 q42 a) (fun i => ⟨⟨PUnit.unit, q55 (q59.run i)⟩, q60 i⟩) q63 :); have q88 := (fun (q65 : Reidx q59.stage) (q66 : (i : ShelfModel.Sample) → (q55 (q59.run
                                                      (q65.run i))).Sensor (q60 (q65.run i))) (q67 : Rep q65.stage r q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q55 (q59.run (q65.run i)))
                                                      (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q56 q59) q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q60 (q65.run i)) q70
                                                      (Rep.reidx q61 q65) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q71 :); have q86 := (fun (q68 : ShelfModel.Sample → ℝ)
                                                      (q69 : Rep q65.stage d q68) => have q85 := (fun (q73 : Reidx q65.stage) (q74 : (i : ShelfModel.Sample) → Alphabet.Expr (q55 (q59.run (q65.run (q73.run i)))) (q60 (q65.run (q73.run i))))
                                                      (q75 : Rep q73.stage x q74) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q59) q65) q73 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q55
                                                      (q59.run (q65.run (q73.run i)))) (@Transfer.Prog.models_empty q73.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q60 (q65.run
                                                      (q73.run i))) q77 (Rep.reidx (Rep.reidx q61 q65) q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q18 _ r _ (fun i => q66 (q73.run i)) q78
                                                      (Rep.reidx q67 q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ d _ (fun i => q68 (q73.run i)) q79 (Rep.reidx q69 q73) :); have q81 := (Transfer.Prog.models_push _
                                                      (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ x _ q74 q80 q75 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q77 :);
                                                      have q84 := (@Transfer.Prog.fits q73.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                      Alphabet.Claim ρ.1.1.1.1.2) (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push
                                                      ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 (Transfer.Prog.push
                                                      ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) q7 q83 d) x) q34 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q55 (q59.run (q65.run (q73.run i)))⟩, q60 (q65.run
                                                      (q73.run i))⟩, q66 (q73.run i)⟩, q68 (q73.run i)⟩, q74 i⟩) q81 q82 :); (Transfer.doneBase q73.stage _ q84 :) :); (Transfer.discharge _ _ q27 _ _ q72 q85 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℝ) q86 :) :); (Transfer.discharge _ _ q18 _ _ q64 q88 :) :); (Transfer.discharge _ _ q11 _ _ q58 q89 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Alphabet) q90 :)
                                                    have q137 := fun (q100 : ShelfModel.Stage) => have q135 := (fun (q101 : ShelfModel.Sample → Alphabet) (q102 : Rep q100 s q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Alphabet) q4 _ s _ q101 (@Transfer.Prog.models_empty q100) q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q103 :); have q134 := (fun (q105 : Reidx q100)
                                                      (q106 : (i : ShelfModel.Sample) → (q101 (q105.run i)).Target) (q107 : Rep q105.stage a q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q101
                                                      (q105.run i)) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx q102 q105) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ q106 q108 q107 :);
                                                      have q110 := (@Transfer.Prog.rep_readType q105.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
                                                      (fun ρ => ρ.2.Target) q11 q42 a) (fun i => ⟨⟨PUnit.unit, q101 (q105.run i)⟩, q106 i⟩) q109 :); have q133 := (fun (q111 : Reidx q105.stage) (q112 : (i : ShelfModel.Sample) → (q101
                                                      (q105.run (q111.run i))).Sensor (q106 (q111.run i))) (q113 : Rep q111.stage r q112) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q101 (q105.run
                                                      (q111.run i))) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx (Rep.reidx q102 q105) q111) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i =>
                                                      q106 (q111.run i)) q116 (Rep.reidx q107 q111) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q117 :); have q131 := (fun
                                                      (q114 : ShelfModel.Sample → ℝ) (q115 : Rep q111.stage (d + e) q114) => have q130 := (fun (q119 : Reidx q111.stage) (q120 : (i : ShelfModel.Sample) → Alphabet.Expr (q101 (q105.run
                                                      (q111.run (q119.run i)))) (q106 (q111.run (q119.run i)))) (q121 : Rep q119.stage x q120) => have q122 := (Rep.reidx (Rep.reidx (Rep.reidx q102 q105) q111) q119 :);
                                                      have q123 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q101 (q105.run (q111.run (q119.run i)))) (@Transfer.Prog.models_empty q119.stage) q122 :);
                                                      have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q106 (q111.run (q119.run i))) q123 (Rep.reidx (Rep.reidx q107 q111) q119) :);
                                                      have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q18 _ r _ (fun i => q112 (q119.run i)) q124 (Rep.reidx q113 q119) :); have q126 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) q7 _ (d + e) _ (fun i => q114 (q119.run i)) q125 (Rep.reidx q115 q119) :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ x _ q120 q126 q121 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q123 :);
                                                      have q129 := (@Transfer.Prog.fits q119.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                      Alphabet.Claim ρ.1.1.1.1.2) (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.push
                                                      ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 (Transfer.Prog.push
                                                      ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) q7 q83 (d + e)) x) q34 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q101 (q105.run (q111.run (q119.run i)))⟩, q106
                                                      (q111.run (q119.run i))⟩, q112 (q119.run i)⟩, q114 (q119.run i)⟩, q120 i⟩) q127 q128 :); (Transfer.doneBase q119.stage _ q129 :) :); (Transfer.discharge _ _ q27 _ _ q118 q130 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111.stage Type ℝ) q131 :) :); (Transfer.discharge _ _ q18 _ _ q110 q133 :) :); (Transfer.discharge _ _ q11 _ _ q104 q134 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 (Type 2) Alphabet) q135 :)
                                                    have q159 := fun (q1 : ShelfModel.Stage) => have q157 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q155 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 e q5) =>
                                                      have q153 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → (q2 (q8.run i)).Target) (q10 : Rep q8.stage a q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Alphabet) q4 _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ρ.2.Target) q11 _ a _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q13 :); have q152 := (fun (q15 : Reidx q8.stage)
                                                      (q16 : (i : ShelfModel.Sample) → (q2 (q8.run (q15.run i))).Sensor (q9 (q15.run i))) (q17 : Rep q15.stage r q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
                                                      (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _
                                                      (fun i => q9 (q15.run i)) q21 (Rep.reidx q10 q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q150 := (fun
                                                      (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q15.stage d q19) => have q149 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → Alphabet.Expr (q2 (q8.run (q15.run (q24.run i))))
                                                      (q9 (q15.run (q24.run i)))) (q26 : Rep q24.stage x q25) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q8.run (q15.run (q24.run i))))
                                                      (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q24) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ e _ (fun i => q5 (q8.run (q15.run
                                                      (q24.run i)))) q52 (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q15) q24) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q11 _ a _ (fun i => q9 (q15.run (q24.run i))) q52
                                                      (Rep.reidx (Rep.reidx q10 q15) q24) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) q18 _ r _ (fun i => q16 (q24.run i)) q93 (Rep.reidx q17 q24) :);
                                                      have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ d _ (fun i => q19 (q24.run i)) q94 (Rep.reidx q20 q24) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ x _ q25 q95 q26 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q96 :);
                                                      have q98 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Claim ρ.1.2) q34 q43 q35 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run
                                                      (q24.run i)))⟩, q5 (q8.run (q15.run (q24.run i)))⟩) (fun i => { target := q9 (q15.run (q24.run i)), sensor := q16 (q24.run i), offset := q19 (q24.run i), expr := q25 i }) q53 q97 :);
                                                      have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q98 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ d _ (fun i => q19 (q24.run i))
                                                      (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ e _ (fun i => q5 (q8.run (q15.run (q24.run i)))) q138
                                                      (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q15) q24) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd d e) _ q139 :);
                                                      have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (d + e) _ (fun i => q19 (q24.run i) + q5 (q8.run (q15.run (q24.run i)))) q94 q140 :);
                                                      have q142 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q27 _ x _ q25 q141 q26 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q137) _ q142 :); have q144 := (Transfer.tr_eq _ _ (Claim.shift q35 e) (see r (d + e) x) _ _ q99 q143 :); have q147 := (fun (q145 : ShelfModel.Sample) => @q0 (q2
                                                      (q8.run (q15.run (q24.run q145)))) (q5 (q8.run (q15.run (q24.run q145)))) (q9 (q15.run (q24.run q145))) (q16 (q24.run q145)) (q19 (q24.run q145)) (q25 q145) :);
                                                      (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q144 q147) :) :); (Transfer.discharge _ _ q27 _ _ q23 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q15.stage Type ℝ) q150 :) :); (Transfer.discharge _ _ q18 _ _ q14 q152 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q155 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q157 :)
                                                    exact Transfer.doneClose _ _ q159); clear s a shift_see r d x e; intro s e a r d x); rfl

namespace Guard

variable (g h : Guard s) (d e : ℝˢ)

theorem mem_shift {c} : c ∈ g.shift d ↔ ∃ b ∈ g, Claim.shift b d = c := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : ℝ), ∀ (x7 : Finset (Alphabet.Claim x5)), ∀ {x8 : Alphabet.Claim x5}, @Iff (@Membership.mem (Alphabet.Claim x5) (Finset (Alphabet.Claim x5)) _ (Alphabet.Guard.shift x6 x7) x8)
     (∃ b ∈ x7, Alphabet.Claim.shift x6 b = x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q9 := claims s
      let q15 := HFinset q9
      let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) d
      have q46 := fun (q22 : ShelfModel.Stage) => have q44 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q22 d q23) => have q42 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q22 s q25) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q25 (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q25 i)) (@Transfer.Prog.models_empty q22) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q29 :); have q41 := (fun (q31 : Reidx q22) (q32 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q25 (q31.run i)))) (q33 : Rep q31.stage g q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q25 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q26 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q23 (q31.run i)) q34
        (Rep.reidx q24 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q15 _ g _ q32 q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _
        (fun i => Alphabet.Claim (q25 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q37 :);
        have q40 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q15 q39 g) q15 (fun i => ⟨⟨⟨PUnit.unit, q25 (q31.run i)⟩, q23 (q31.run i)⟩, q32 i⟩) q36 q38 :); (Transfer.doneBase q31.stage _ q40 :) :);
        (Transfer.discharge _ _ q15 _ _ q30 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Alphabet) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q44 :)
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :); have q95 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 d q5) => have q94 := (fun (q12 : Reidx q1)
        (q13 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q12.run i)))) (q14 : Rep q12.stage g q13) => have q92 := (fun (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q12.run (q16.run i))))
        (q18 : Rep q16.stage c q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q12.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q12) q16) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q2 (q12.run (q16.run i))))
        (@Transfer.Prog.models_empty q16.stage) q20 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q5 (q12.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q6 q12) q16) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q15 _ g _ (fun i => q13 (q16.run i)) q47 (Rep.reidx q14 q16) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q48 :);
        have q50 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q9) (shift g d) (fun i =>
        ⟨PUnit.unit, Alphabet.Claim (q2 (q12.run (q16.run i)))⟩) (fun i => Alphabet.Guard.shift (q5 (q12.run (q16.run i))) (q13 (q16.run i))) q21 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ c _ q17 q50 q18 :);
        have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :); have q86 := (fun (q53 : Obj.El q9) (q54 : Reidx q16.stage) (q55 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q12.run (q16.run (q54.run i)))))
        (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Claim (q2 (q12.run (q16.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ s _ (Rep.reidx (Rep.reidx q3 q12) q16) q54))) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ g _ (fun i => q13 (q16.run (q54.run i))) q57 (@Rep.reidx _ q15 _ g _ (Rep.reidx q14 q16) q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q9 _ q53 _ q55 q58 q56 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q59 :); have q80 := (fun (q61 : ShelfModel.Stage) => have q78 := (fun (q62 : ShelfModel.Sample → Alphabet)
        (q63 : Rep q61 s q62) => have q76 := (fun (q64 : Reidx q61) (q65 : (i : ShelfModel.Sample) → Alphabet.Claim (q62 (q64.run i))) (q66 : Rep q64.stage q53 q65) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
        (fun i => q62 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q63 q64) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q69 :); have q74 := (fun (q67 : ShelfModel.Sample → ℝ)
        (q68 : Rep q64.stage d q67) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q67 q69 q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q9 _ q53 _ q65 q70 q66 :);
        have q73 := (@Transfer.Prog.fits q64.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Claim.shift ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Claim ρ.1.2) q9 q39 q53) q9 (fun i => ⟨⟨⟨PUnit.unit, q62 (q64.run i)⟩, q67 i⟩, q65 i⟩) q71 q72 :); (Transfer.doneBase q64.stage _ q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type ℝ) q74 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q61 _ _ _ _ (@Transfer.Prog.models_push q61 (PUnit.{1}) _ q4 _ s _ q62
        (@Transfer.Prog.models_empty q61) q63)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 2) Alphabet) q78 :) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q12.run
        (q16.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q16) q54) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q5 (q12.run (q16.run
        (q54.run i)))) q81 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q16) q54) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q9 _ q53 _ q55 q82 q56 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q80) _ q83 :); have q85 := (Transfer.tr_eq _ _ (Claim.shift q53 d) _ _ _ q84 (Rep.reidx q18 q54) :); (Transfer.tr_and _ _ _ _ q60 q85 :) :); have q87 := (Transfer.tr_ex q9 _ (fun b =>
        b ∈ g ∧ Claim.shift b d = c) (fun i b => b ∈ q13 (q16.run i) ∧ Alphabet.Claim.shift (q5 (q12.run (q16.run i))) b = q17 i) q20 q86 :); have q90 := (fun (q88 : ShelfModel.Sample) => @q0 (q2 (q12.run (q16.run q88))) (q5 (q12.run
        (q16.run q88))) (q13 (q16.run q88)) (q17 q88) :); have q91 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q52 q87) q90 :); (Transfer.doneBase q16.stage _ q91 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ s q2 q3 q12))) q92 :) :); (Transfer.discharge _ _ q15 _ _ q11 q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q97 :)
      exact Transfer.doneClose _ _ q99); clear s g d mem_shift c; intro s d g c); exact Finset.mem_image

@[simp] theorem bot_shift : (⊥ : Guard s).shift d = ⊥ := by (suffices q0 : ∀ {s : Alphabet} (d : ℝ), Eq (α := Finset (Alphabet.Claim s)) (Alphabet.Guard.shift d ∅) ∅ from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q18 := HFinset (claims s)
                                                                have q28 := fun (q6 : ShelfModel.Stage) => have q26 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 d q7) => have q24 := (fun (q9 : ShelfModel.Sample → Alphabet)
                                                                  (q10 : Rep q6 s q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q9 (@Transfer.Prog.models_empty q6) q10 :);
                                                                  have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
                                                                  (claims s) _ (fun i => Alphabet.Claim (q9 i)) (@Transfer.Prog.models_empty q6) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q13 :);
                                                                  have q23 := (fun (q15 : Reidx q6) (q16 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q9 (q15.run i)))) (q17 : Rep q15.stage (I := q18) (α := fun
                                                                  (i : ShelfModel.Sample) => Finset (Alphabet.Claim (q9 (q15.run i)))) ⊥ q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i =>
                                                                  q9 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q10 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q7
                                                                  (q15.run i)) q19 (Rep.reidx q8 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ ⊥ _ q16 q20 q17 :);
                                                                  have q22 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) _ q18 _ q21 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q19))) :);
                                                                  (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.discharge _ _ q18 _ _ q14 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Alphabet) q24 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q26 :)
                                                                have q29 := @HFinset.instEmptyCollectionEl._proof_1 (claims s)
                                                                have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Alphabet) (fixed Alphabet) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q30 :);
                                                                  have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 i))
                                                                  (@Transfer.Prog.models_empty q1) q31 :); have q40 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                  (fixed ℝ) _ d _ q4 q30 q5 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ ⊥ _ (fun i => ∅) q33
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q34 :); have q36 := (Transfer.tr_eq _ _
                                                                  (shift ⊥ d) _ _ _ q35 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q38 := (fun (q37 : ShelfModel.Sample) => @q0 (q2 q37) (q4 q37) :); (Transfer.doneBase q1 _
                                                                  (Transfer.finish _ _ q36 q38) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q40 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q42 :)
                                                                exact Transfer.doneClose _ _ q44); clear s d bot_shift; intro s d); exact Finset.image_empty ..

@[simp] theorem sup_shift : (g ⊔ h).shift d = g.shift d ⊔ h.shift d := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : ℝ), ∀ (x7 : Finset (Alphabet.Claim x5)), ∀ (x8 : Finset (Alphabet.Claim x5)), @Eq (Finset (Alphabet.Claim x5)) (Alphabet.Guard.shift x6 (x7 ∪ x8))
     (Alphabet.Guard.shift x6 x7 ∪ Alphabet.Guard.shift x6 x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q9 := GermKit.U.standard (Type 1)
      let q10 := claims s
      let q16 := HFinset q10
      let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) d
      have q46 := fun (q22 : ShelfModel.Stage) => have q44 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q22 d q23) => have q42 := (fun (q25 : ShelfModel.Sample → Alphabet) (q26 : Rep q22 s q25) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q25 (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q25 i)) (@Transfer.Prog.models_empty q22) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q29 :);
        have q41 := (fun (q31 : Reidx q22) (q32 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q25 (q31.run i)))) (q33 : Rep q31.stage (g ⊔ h) q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q25
        (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q26 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q23 (q31.run i)) q34 (Rep.reidx q24 q31) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ (g ⊔ h) _ q32 q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q25 (q31.run i)))
        (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q37 :); have q40 := (@Transfer.Prog.fits q31.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q16 q39 (g ⊔ h)) q16 (fun i => ⟨⟨⟨PUnit.unit, q25 (q31.run i)⟩, q23 (q31.run i)⟩, q32 i⟩) q36 q38 :); (Transfer.doneBase q31.stage _ q40 :) :); (Transfer.discharge _ _ q16 _ _ q30 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Alphabet) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q44 :)
      have q55 := @HFinset.instUnionEl._proof_1 q10 (shift g d) (shift h d)
      have q79 := fun (q56 : ShelfModel.Stage) => have q77 := (fun (q57 : ShelfModel.Sample → ℝ) (q58 : Rep q56 d q57) => have q75 := (fun (q59 : ShelfModel.Sample → Alphabet) (q60 : Rep q56 s q59) =>
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q59 (@Transfer.Prog.models_empty q56) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q59 i)) (@Transfer.Prog.models_empty q56) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q63 :);
        have q74 := (fun (q65 : Reidx q56) (q66 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q59 (q65.run i)))) (q67 : Rep q65.stage g q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q59
        (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q60 q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q57 (q65.run i)) q68 (Rep.reidx q58 q65) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ g _ q66 q69 q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q59 (q65.run i)))
        (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q68) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q65.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q16 q39 g) q16 (fun i => ⟨⟨⟨PUnit.unit, q59 (q65.run i)⟩, q57 (q65.run i)⟩, q66 i⟩) q70 q72 :); (Transfer.doneBase q65.stage _ q73 :) :); (Transfer.discharge _ _ q16 _ _ q64 q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 2) Alphabet) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℝ) q77 :)
      let q81 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q9 Transfer.Prog.empty q10
      have q106 := fun (q83 : ShelfModel.Stage) => have q104 := (fun (q84 : ShelfModel.Sample → ℝ) (q85 : Rep q83 d q84) => have q102 := (fun (q86 : ShelfModel.Sample → Alphabet) (q87 : Rep q83 s q86) =>
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q86 (@Transfer.Prog.models_empty q83) q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q88 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q86 i)) (@Transfer.Prog.models_empty q83) q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q90 :);
        have q101 := (fun (q92 : Reidx q83) (q93 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q86 (q92.run i)))) (q94 : Rep q92.stage h q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q86
        (q92.run i)) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q87 q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q84 (q92.run i)) q95 (Rep.reidx q85 q92) :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _ h _ q93 q96 q94 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q86 (q92.run i)))
        (@Transfer.Prog.models_empty q92.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q95) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q98 :); have q100 := (@Transfer.Prog.fits q92.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q16 q39 h) q16 (fun i => ⟨⟨⟨PUnit.unit, q86 (q92.run i)⟩, q84 (q92.run i)⟩, q93 i⟩) q97 q99 :); (Transfer.doneBase q92.stage _ q100 :) :); (Transfer.discharge _ _ q16 _ _ q91 q101 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 2) Alphabet) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 Type ℝ) q104 :)
      have q121 := fun (q1 : ShelfModel.Stage) => have q119 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q117 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 d q5) => have q116 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Claim (q2 (q13.run i)))) (q15 : Rep q13.stage g q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ s q2 q3 q13))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q17 :); have q115 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q13.run (q19.run i))))) (q21 : Rep q19.stage h q20) => have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q13) q19) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q5 (q13.run
        (q19.run i))) q47 (Rep.reidx (Rep.reidx q6 q13) q19) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q9 _ q10 _ (fun i => Alphabet.Claim (q2 (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q47) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q16 _ g _ (fun i => q14 (q19.run i)) q49 (Rep.reidx q15 q19) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.1.2) q16 _ h _ q20 q50 q21 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q10 g h) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q16 _
        (g ⊔ h) _ (fun i => q14 (q19.run i) ∪ q20 i) q48 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q53 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _
        (@Transfer.Prog.models_push _ _ _ q16 q39 g _ _ q48 (Rep.reidx q15 q19)) :); have q82 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q16 q81 (shift g d) (fun i =>
        ⟨PUnit.unit, Alphabet.Claim (q2 (q13.run (q19.run i)))⟩) (fun i => Alphabet.Guard.shift (q5 (q13.run (q19.run i))) (q14 (q19.run i))) q49 q80 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q16 _ h _ q20 q48 q21 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q107 :); have q109 := (@Transfer.Prog.models_push q19.stage
        ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q16 q81 (shift g d)) (shift h d) (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (q2 (q13.run
        (q19.run i)))⟩, Alphabet.Guard.shift (q5 (q13.run (q19.run i))) (q14 (q19.run i))⟩) (fun i => Alphabet.Guard.shift (q5 (q13.run (q19.run i))) (q20 i)) q82 q108 :); have q110 := (Transfer.tr_eq _ _ (shift (g ⊔ h) d) _ _ _ q54
        (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q109) :); have q113 := (fun (q111 : ShelfModel.Sample) => @q0 (q2 (q13.run (q19.run q111))) (q5 (q13.run (q19.run q111))) (q14 (q19.run q111)) (q20 q111) :); (Transfer.doneBase q19.stage _
        (Transfer.finish _ _ q110 q113) :) :); (Transfer.discharge _ _ q16 _ _ q18 q115 :) :); (Transfer.discharge _ _ q16 _ _ q12 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q117 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q119 :)
      exact Transfer.doneClose _ _ q121); clear s g h d sup_shift; intro s d g h); exact Finset.image_union ..

@[simp] theorem only_shift (c : Claim s) : ({c} : Guard s).shift d = {c.shift d} := by
  (suffices q0 : ∀ {s : Alphabet} (d : ℝ) (c : Alphabet.Claim s), Eq (α := Finset (Alphabet.Claim s)) (Alphabet.Guard.shift d {c}) {Alphabet.Claim.shift d c} from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q10 := claims s
      let q23 := HFinset q10
      let q24 : (Guard s) := {c}
      let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s) d
      have q37 := fun (q11 : ShelfModel.Stage) => have q35 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q11 d q12) => have q33 := (fun (q14 : ShelfModel.Sample → Alphabet) (q15 : Rep q11 s q14) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (q14 i)) (@Transfer.Prog.models_empty q11) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q18 :); have q32 := (fun (q20 : Reidx q11) (q21 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q14 (q20.run i)))) (q22 : Rep q20.stage (α := fun (i : ShelfModel.Sample) => Finset (Alphabet.Claim (q14
        (q20.run i)))) q24 q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q14 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q15 q20) :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q12 (q20.run i)) q25 (Rep.reidx q13 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q23 _ q24 _ q21 q26 q22 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (q14 (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q28 :); have q31 := (@Transfer.Prog.fits q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2)
        (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q23 q30 q24) q23 (fun i => ⟨⟨⟨PUnit.unit, q14 (q20.run i)⟩, q12
        (q20.run i)⟩, q21 i⟩) q27 q29 :); (Transfer.doneBase q20.stage _ q31 :) :); (Transfer.discharge _ _ q23 _ _ q19 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Alphabet) q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q35 :)
      have q45 := @HFinset.instSingletonEl._proof_1 q10 (Claim.shift c d)
      have q65 := fun (q46 : ShelfModel.Stage) => have q63 := (fun (q47 : ShelfModel.Sample → Alphabet) (q48 : Rep q46 s q47) => have q61 := (fun (q49 : Reidx q46) (q50 : (i : ShelfModel.Sample) → Alphabet.Claim (q47 (q49.run i)))
        (q51 : Rep q49.stage c q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q47 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q48 q49) :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q54 :); have q59 := (fun (q52 : ShelfModel.Sample → ℝ) (q53 : Rep q49.stage d q52) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q52 q54 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q10 _ c _ q50 q55 q51 :); have q58 := (@Transfer.Prog.fits q49.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Alphabet.Claim ρ.1.2) (fun ρ => Alphabet.Claim ρ.1.1.2) (fun ρ => Alphabet.Claim.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ =>
        Alphabet.Claim ρ.1.2) q10 q30 c) q10 (fun i => ⟨⟨⟨PUnit.unit, q47 (q49.run i)⟩, q52 i⟩, q50 i⟩) q56 q57 :); (Transfer.doneBase q49.stage _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49.stage Type ℝ) q59 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q46 _ _ _ _ (@Transfer.Prog.models_push q46 (PUnit.{1}) _ q4 _ s _ q47 (@Transfer.Prog.models_empty q46) q48)) q61 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Alphabet) q63 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q75 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 d q5) => have q73 := (fun (q7 : Reidx q1)
        (q8 : (i : ShelfModel.Sample) → Alphabet.Claim (q2 (q7.run i))) (q9 : Rep q7.stage c q8) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (q2 (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ s q2 q3 q7))) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q10 _ c _ q8 q38 q9 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q10 c) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q5 (q7.run i)) q41 (Rep.reidx q6 q7) :);
        have q43 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q23 q30 q24 (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q5 (q7.run i)⟩) (fun i => {q8 i}) q42 q40 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q43 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.1.2) q10 _ c _ q8 q42 q9 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q65) _ q66 :); have q68 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty q10) (Claim.shift c d) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q7.run i))⟩) (fun i => Alphabet.Claim.shift (q5 (q7.run i)) (q8 i)) q38 q67 :); have q69 := (Transfer.tr_eq _ _ (shift q24 d) _ _ _ q44
        (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q68) :); have q71 := (fun (q70 : ShelfModel.Sample) => @q0 (q2 (q7.run q70)) (q5 (q7.run q70)) (q8 q70) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q69 q71) :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q77 :)
      exact Transfer.doneClose _ _ q79); clear s d only_shift c; intro s d c); exact Finset.image_singleton ..

@[simp] theorem shift_shift : (g.shift d).shift e = g.shift (d+e) := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : ℝ), ∀ (x7 : ℝ), ∀ (x8 : Finset (Alphabet.Claim x5)), @Eq (Finset (Alphabet.Claim x5)) (Alphabet.Guard.shift x6 (Alphabet.Guard.shift x7 x8)) (Alphabet.Guard.shift (x7 + x6) x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q7 := fixed ℝ
      let q12 := claims s
      let q18 := HFinset q12
      let q36 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s
      let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q7 q36 e
      have q44 := fun (q19 : ShelfModel.Stage) => have q42 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q19 e q20) => have q40 := (fun (q22 : ShelfModel.Sample → Alphabet) (q23 : Rep q19 s q22) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q22 (@Transfer.Prog.models_empty q19) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _ (fun i => Alphabet.Claim (q22 i)) (@Transfer.Prog.models_empty q19) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q26 :); have q39 := (fun (q28 : Reidx q19) (q29 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q22 (q28.run i)))) (q30 : Rep q28.stage (shift g d) q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) q4 _ s _ (fun i => q22 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q23 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ e _ (fun i => q20 (q28.run i)) q31 (Rep.reidx q21 q28) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ (shift g d) _ q29 q32 q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _ (fun i =>
        Alphabet.Claim (q22 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q34 :);
        have q38 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 q37 (shift g d)) q18 (fun i => ⟨⟨⟨PUnit.unit, q22 (q28.run i)⟩, q20 (q28.run i)⟩, q29 i⟩) q33 q35 :); (Transfer.doneBase q28.stage _ q38 :) :);
        (Transfer.discharge _ _ q18 _ _ q27 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Alphabet) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q42 :)
      let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q7 q36 d
      have q72 := fun (q47 : ShelfModel.Stage) => have q70 := (fun (q48 : ShelfModel.Sample → ℝ) (q49 : Rep q47 d q48) => have q68 := (fun (q50 : ShelfModel.Sample → Alphabet) (q51 : Rep q47 s q50) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q50 (@Transfer.Prog.models_empty q47) q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q52 :);
        have q54 := (@Transfer.Prog.models_push q47 (PUnit.{1}) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q12 (fun i => PUnit.unit) (fun i => Alphabet.Claim (q50 i)) (@Transfer.Prog.models_empty q47) q53 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q54 :); have q67 := (fun (q56 : Reidx q47) (q57 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q50 (q56.run i)))) (q58 : Rep q56.stage g q57) =>
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q50 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q51 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ d _
        (fun i => q48 (q56.run i)) q59 (Rep.reidx q49 q56) :); have q62 := (@Transfer.Prog.models_push q56.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 q61 g (fun i => ⟨⟨PUnit.unit, q50
        (q56.run i)⟩, q48 (q56.run i)⟩) q57 q60 q58 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q59 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _
        (fun i => Alphabet.Claim (q50 (q56.run i))) (@Transfer.Prog.models_empty q56.stage) q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q64 :); have q66 := (@Transfer.Prog.fits q56.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q18 q61 g) q18 (fun i => ⟨⟨⟨PUnit.unit, q50 (q56.run i)⟩, q48 (q56.run i)⟩, q57 i⟩) q62 q65 :); (Transfer.doneBase q56.stage _ q66 :) :); (Transfer.discharge _ _ q18 _ _ q55 q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Alphabet) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℝ) q70 :)
      let q90 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) q7 q36 (d + e)
      have q101 := fun (q76 : ShelfModel.Stage) => have q99 := (fun (q77 : ShelfModel.Sample → ℝ) (q78 : Rep q76 (d + e) q77) => have q97 := (fun (q79 : ShelfModel.Sample → Alphabet) (q80 : Rep q76 s q79) =>
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q79 (@Transfer.Prog.models_empty q76) q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q81 :);
        have q83 := (@Transfer.Prog.models_push q76 (PUnit.{1}) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q12 (fun i => PUnit.unit) (fun i => Alphabet.Claim (q79 i)) (@Transfer.Prog.models_empty q76) q82 :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q83 :); have q96 := (fun (q85 : Reidx q76) (q86 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q79 (q85.run i)))) (q87 : Rep q85.stage g q86) =>
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q79 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q80 q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (d + e) _
        (fun i => q77 (q85.run i)) q88 (Rep.reidx q78 q85) :); have q91 := (@Transfer.Prog.models_push q85.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 q90 g (fun i => ⟨⟨PUnit.unit, q79
        (q85.run i)⟩, q77 (q85.run i)⟩) q86 q89 q87 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q88 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _
        (fun i => Alphabet.Claim (q79 (q85.run i))) (@Transfer.Prog.models_empty q85.stage) q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q93 :); have q95 := (@Transfer.Prog.fits q85.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q18 q90 g) q18 (fun i => ⟨⟨⟨PUnit.unit, q79 (q85.run i)⟩, q77 (q85.run i)⟩, q86 i⟩) q91 q94 :); (Transfer.doneBase q85.stage _ q95 :) :); (Transfer.discharge _ _ q18 _ _ q84 q96 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 2) Alphabet) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 Type ℝ) q99 :)
      have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q12 _ (fun i => Alphabet.Claim (q2 i))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q13 :); have q116 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 e q5) => have q114 := (fun (q8 : ShelfModel.Sample → ℝ)
        (q9 : Rep q1 d q8) => have q113 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q15.run i)))) (q17 : Rep q15.stage g q16) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _
        (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ e _ (fun i => q5 (q15.run i)) q45 (Rep.reidx q6 q15) :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ q18 q61 g _ q16 (@Transfer.Prog.models_push _ _ _ q7 q36 d _ _ q45 (@Rep.reidx q1 q7 _ d q8 q9 q15)) q17) :);
        have q74 := (@Transfer.Prog.models_push.{2, 1} q15.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 q37 (shift g d) (fun i => ⟨⟨PUnit.unit, q2 (q15.run i)⟩, q5 (q15.run i)⟩) (fun i =>
        Alphabet.Guard.shift (q8 (q15.run i)) (q16 i)) q46 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q74 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ d _ (fun i => q8
        (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q9 q15) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ e _ (fun i => q5 (q15.run i)) q102 (Rep.reidx q6 q15) :);
        have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd d e) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (d + e) _ (fun i => q8 (q15.run i) + q5 (q15.run i)) q45 q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q18 _ g _ q16 q105 q17 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ q106 :); have q108 := (Transfer.tr_eq _ _
        (shift (shift g d) e) (shift g (d + e)) _ _ q75 q107 :); have q111 := (fun (q109 : ShelfModel.Sample) => @q0 (q2 (q15.run q109)) (q5 (q15.run q109)) (q8 (q15.run q109)) (q16 q109) :); (Transfer.doneBase q15.stage _
        (Transfer.finish _ _ q108 q111) :) :); (Transfer.discharge _ _ q18 _ _ q14 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q118 :)
      exact Transfer.doneClose _ _ q120); clear s g d e shift_shift; intro s e d g)
  unfold Alphabet.Guard.shift
  rw [Finset.image_image]
  apply Finset.image_congr
  intro c _; simp [Alphabet.Claim.shift,add_assoc]

@[simp] theorem shift_zero : g.shift 0 = g := by
  (suffices q0 : ∀ {x3 : Alphabet}, ∀ (x4 : Finset (Alphabet.Claim x3)), @Eq (Finset (Alphabet.Claim x3)) (Alphabet.Guard.shift 0 x4) x4 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := HFinset (claims s)
      have q33 := fun (q12 : ShelfModel.Stage) => have q31 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : @Rep q12 (fixed ℝ) (fun i => ℝ) 0 q13) => have q29 := (fun (q15 : ShelfModel.Sample → Alphabet) (q16 : Rep q12 s q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q15 (@Transfer.Prog.models_empty q12) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q15 i)) (@Transfer.Prog.models_empty q12) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q19 :); have q28 := (fun (q21 : Reidx q12) (q22 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q15 (q21.run i)))) (q23 : Rep q21.stage g q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q15 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q16 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => q13 (q21.run i)) q24
        (Rep.reidx q14 q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q11 _ g _ q22 q25 q23 :); have q27 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ =>
        Alphabet.Guard.shift ρ.1.2 ρ.2) _ q11 _ q26 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q24))) :);
        (Transfer.doneBase q21.stage _ q27 :) :); (Transfer.discharge _ _ q11 _ _ q20 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Alphabet) q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℝ) q31 :)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _
        (fun i => Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q41 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset
        (Alphabet.Claim (q2 (q8.run i)))) (q10 : Rep q8.stage g q9) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q34 (@Transfer.tr_std q8.stage ℝ 0) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q11 _ g _ q9 q35 q10 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => @q0 (q2 (q8.run q38)) (q9 q38) :); have q40 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (shift g 0) _ _ _ q37 q10) q39 :); (Transfer.doneBase q8.stage _ q40 :) :); (Transfer.discharge _ _ q11 _ _ q7 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q42 :)
      exact Transfer.doneClose _ _ q44); clear s g shift_zero; intro s g)
  unfold Alphabet.Guard.shift Alphabet.Claim.shift
  simp

theorem load_shift (u : Op s) : u ▷ g.shift d = (u ▷ g).shift d := by
  (suffices q0 : ∀ {x5 : Alphabet}, ∀ (x6 : Alphabet.Op x5), ∀ (x7 : ℝ), ∀ (x8 : Finset (Alphabet.Claim x5)), @Eq (Finset (Alphabet.Claim x5)) (Alphabet.Op.load x6 (Alphabet.Guard.shift x7 x8)) (Alphabet.Guard.shift x7
     (Alphabet.Op.load x6 x8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Alphabet
      let q10 := GermKit.U.standard (Type 1)
      let q11 := claims s
      let q17 := HFinset q11
      let q34 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) q4 Transfer.Prog.empty s
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (ops s) q34 u
      have q42 := fun (q18 : ShelfModel.Stage) => have q40 := (fun (q19 : ShelfModel.Sample → Alphabet) (q20 : Rep q18 s q19) => have q38 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Alphabet.Op (q19 (q21.run i)))
        (q23 : Rep q21.stage u q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Claim (q19 (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q18 q4 _ s q19 q20 q21))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q24 :); have q37 := (fun
        (q26 : Reidx q21.stage) (q27 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q19 (q21.run (q26.run i))))) (q28 : Rep q26.stage (shift g d) q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i =>
        q19 (q21.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q20 q21) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q22 (q26.run i)) q29
        (Rep.reidx q23 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 _ (shift g d) _ q27 q30 q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i =>
        Alphabet.Claim (q19 (q21.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q32 :);
        have q36 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 q35 (shift g d)) q17 (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run (q26.run i))⟩, q22 (q26.run i)⟩, q27 i⟩) q31 q33 :);
        (Transfer.doneBase q26.stage _ q36 :) :); (Transfer.discharge _ _ q17 _ _ q25 q37 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ s _ q19
        (@Transfer.Prog.models_empty q18) q20)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Alphabet) q40 :)
      let q59 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) q34 d
      have q70 := fun (q45 : ShelfModel.Stage) => have q68 := (fun (q46 : ShelfModel.Sample → ℝ) (q47 : Rep q45 d q46) => have q66 := (fun (q48 : ShelfModel.Sample → Alphabet) (q49 : Rep q45 s q48) =>
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q48 (@Transfer.Prog.models_empty q45) q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q50 :);
        have q52 := (@Transfer.Prog.models_push q45 (PUnit.{1}) (fun ρ => Type 1) q10 Transfer.Prog.empty q11 (fun i => PUnit.unit) (fun i => Alphabet.Claim (q48 i)) (@Transfer.Prog.models_empty q45) q51 :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q52 :); have q65 := (fun (q54 : Reidx q45) (q55 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q48 (q54.run i)))) (q56 : Rep q54.stage g q55) =>
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q48 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q49 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
        (fun i => q46 (q54.run i)) q57 (Rep.reidx q47 q54) :); have q60 := (@Transfer.Prog.models_push q54.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 q59 g (fun i => ⟨⟨PUnit.unit, q48
        (q54.run i)⟩, q46 (q54.run i)⟩) q55 q58 q56 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q57 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Claim (q48
        (q54.run i))) (@Transfer.Prog.models_empty q54.stage) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q62 :); have q64 := (@Transfer.Prog.fits q54.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q17 q59 g) q17 (fun i => ⟨⟨⟨PUnit.unit, q48 (q54.run i)⟩, q46 (q54.run i)⟩, q55 i⟩) q60 q63 :); (Transfer.doneBase q54.stage _ q64 :) :); (Transfer.discharge _ _ q17 _ _ q53 q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Alphabet) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 Type ℝ) q68 :)
      have q100 := fun (q76 : ShelfModel.Stage) => have q98 := (fun (q77 : ShelfModel.Sample → ℝ) (q78 : Rep q76 d q77) => have q96 := (fun (q79 : ShelfModel.Sample → Alphabet) (q80 : Rep q76 s q79) =>
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q79 (@Transfer.Prog.models_empty q76) q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q81 :);
        have q83 := (@Transfer.Prog.models_push q76 (PUnit.{1}) (fun ρ => Type 1) q10 Transfer.Prog.empty q11 (fun i => PUnit.unit) (fun i => Alphabet.Claim (q79 i)) (@Transfer.Prog.models_empty q76) q82 :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q83 :); have q95 := (fun (q85 : Reidx q76) (q86 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q79 (q85.run i)))) (q87 : Rep q85.stage (Op.load u g) q86) =>
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q79 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q80 q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
        (fun i => q77 (q85.run i)) q88 (Rep.reidx q78 q85) :); have q90 := (@Transfer.Prog.models_push q85.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 q59 (Op.load u g) (fun i =>
        ⟨⟨PUnit.unit, q79 (q85.run i)⟩, q77 (q85.run i)⟩) q86 q89 q87 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q88 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i =>
        Alphabet.Claim (q79 (q85.run i))) (@Transfer.Prog.models_empty q85.stage) q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q92 :); have q94 := (@Transfer.Prog.fits q85.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Guard.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q17 q59 (Op.load u g)) q17 (fun i => ⟨⟨⟨PUnit.unit, q79 (q85.run i)⟩, q77 (q85.run i)⟩, q86 i⟩) q90 q93 :); (Transfer.doneBase q85.stage _ q94 :) :); (Transfer.discharge _ _ q17 _ _ q84 q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 2) Alphabet) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 Type ℝ) q98 :)
      have q126 := fun (q101 : ShelfModel.Stage) => have q124 := (fun (q102 : ShelfModel.Sample → Alphabet) (q103 : Rep q101 s q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ q102
        (@Transfer.Prog.models_empty q101) q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Op ρ.2) _ _ q104 :); have q123 := (fun (q106 : Reidx q101) (q107 : (i : ShelfModel.Sample) → Alphabet.Op (q102 (q106.run i)))
        (q108 : Rep q106.stage u q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q102 (q106.run i)) (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q103 q106) :);
        have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Claim (q102 (q106.run i)))
        (@Transfer.Prog.models_empty q106.stage) q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q111 :); have q122 := (fun (q113 : Reidx q106.stage) (q114 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim
        (q102 (q106.run (q113.run i))))) (q115 : Rep q113.stage g q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q102 (q106.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx
        (Rep.reidx q103 q106) q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q107 (q113.run i)) q116 (Rep.reidx q108 q113) :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset (Alphabet.Claim ρ.1.2)) q17 _ g _ q114 q117 q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Claim (q102 (q106.run (q113.run i)))) (@Transfer.Prog.models_empty q113.stage)
        (@Transfer.Prog.rep_readType _ _ _ q34 _ q116) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q119 :); have q121 := (@Transfer.Prog.fits q113.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 q35 g) q17 (fun i => ⟨⟨⟨PUnit.unit, q102 (q106.run (q113.run i))⟩, q107 (q113.run i)⟩, q114 i⟩) q118 q120 :);
        (Transfer.doneBase q113.stage _ q121 :) :); (Transfer.discharge _ _ q17 _ _ q112 q122 :) :); (Transfer.discharge _ _ (ops s) _ _ q105 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type 2) Alphabet) q124 :)
      have q143 := fun (q1 : ShelfModel.Stage) => have q141 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q139 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q5.run i)))
        (q7 : Rep q5.stage u q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q10 _ q11 _ (fun i => Alphabet.Claim (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ s _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ s q2 q3 q5))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q137 := (fun
        (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q5.stage d q8) => have q136 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q5.run (q14.run i))))) (q16 : Rep q14.stage g q15) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) q4 _ s _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q5) q14) :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q6 (q14.run i)) q43 (Rep.reidx q7 q14) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q8 (q14.run i)) q43 (Rep.reidx q9 q14) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 _ g _ q15 q71 q16 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q72 :);
        have q74 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 q35 (shift g d) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q14.run i))⟩, q6 (q14.run i)⟩)
        (fun i => Alphabet.Guard.shift (q8 (q14.run i)) (q15 i)) q44 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q74 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim ρ.1.2)) q17 _ g _ q15 q44 q16 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ q127 :); have q129 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ)
        (fun ρ => Finset (Alphabet.Claim ρ.1.2)) q17 q59 (Op.load u g) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q14.run i))⟩, q8 (q14.run i)⟩) (fun i => Alphabet.Op.load (q6 (q14.run i)) (q15 i)) q71 q128 :);
        have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ q129 :); have q131 := (Transfer.tr_eq _ _ (Op.load u (shift g d)) (shift (Op.load u g) d) _ _ q75 q130 :); have q134 := (fun
        (q132 : ShelfModel.Sample) => @q0 (q2 (q5.run (q14.run q132))) (q6 (q14.run q132)) (q8 (q14.run q132)) (q15 q132) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q131 q134) :) :);
        (Transfer.discharge _ _ q17 _ _ q13 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℝ) q137 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q141 :)
      exact Transfer.doneClose _ _ q143); clear s g d load_shift u; intro s u d g)
  unfold Alphabet.Op.load Alphabet.Guard.shift
  rw [Finset.image_image,Finset.image_image]; rfl

/-- Plug into socket with time shift, also shifting all offsets. -/
def move (g : Guard s) (f : Socket s) (d : ℝˢ) : Guard s :=
  (post f d ▷ g).shift d

theorem move_move (f i : Socket s) :
    (g.move f d).move i e = g.move (i.comp f) (e+d) := by
  simp only [move,load_shift,shift_shift, ← Op.mul_load, Op.post_mul_post, add_comm d]
