-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Stencil
public import OAI.NumberTheory.EllipticRank.Arrow.Screen
public import OAI.NumberTheory.EllipticRank.Arrow.Refrain
public import OAI.NumberTheory.EllipticRank.FQ.Ore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

variable (z : Performance)

open HX

def env : (fixed Housing.Env) := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Env) (fun ρ => (delta% ρ.2).dial.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
  (delta% z.1)) (fixed Housing.Env) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                        (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q4
                                        (@Transfer.tr_std q1 Type Housing.Env) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                                      exact Transfer.doneClose _ _ q8))
def stock : Housing.Stencil.Stocks z.env := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock (delta% ρ.2).dial.d) (fun ρ => (delta% ρ.2).stock) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1)) (Housing.Stencil.Stocks (env z)) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Production) (q7 : Rep q5 z.p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                   (fixed Production) _ z.p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q8
                                                   (@Transfer.tr_std q5 Type Housing.Env) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Production) q10 :)
                                                 have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                   (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q4 :);
                                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q13 :);
                                                   have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock ρ.2.d) _ _ q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _
                                                   (Housing.Stencil.Stocks (env z)) _ q4 q15 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q17 :)
                                                 exact Transfer.doneClose _ _ q19))

@[implicit_reducible] def Table := Housing.Stencil.Tables z.env z.stock
@[implicit_reducible] def Scalar := Housing.Stencil.Scalars z.env z.stock

@[implicit_reducible] def Valid (a : z.Table) := Housing.Stencil.Valid z.env z.stock a
@[implicit_reducible] def Admits (a : z.Scalar) := Housing.Stencil.Admits z.env z.stock a

@[implicit_reducible] def Ready (tol : ℝˢ) (a : z.Table) :=
  Housing.Stencil.ReadyAt z.env z.stock tol a

theorem ready_valid {tol a} (h : z.Ready tol a) : z.Valid a := by
  (suffices q0 : ∀ (capture : Production) {tol : ℝ} {a : Housing.Stock.Table capture.stock}, Housing.Ready capture.dial.toEnv capture.stock tol a → Housing.Gate capture.stock a from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q9 (@Transfer.tr_std q6 Type Housing.Env) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
      have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _ (Housing.Stencil.Stocks (env z)) _ q20 (@Transfer.Prog.rep_readType q17 _ _ _ _
        (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17) (@Transfer.Prog.rep_read q17 _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q20))) :); (Transfer.doneBase q17 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
      let q26 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
      let q27 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q26
      let q38 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q27 q26 (stock z))
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i =>
        (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q15 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q28 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
        Housing.Stock ρ.2.d) q27 q26 (stock z) (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q16 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q28 :); have q53 := (fun
        (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 tol q4) => have q52 := (fun (q30 : Reidx q1) (q31 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q30.run i)).stock) (q32 : Rep q30.stage a q31) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q30.run i)).dial.toEnv) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q30))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q3 q30) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q34 :);
        have q36 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q27 q26 (stock z) (fun i => ⟨PUnit.unit, (q2 (q30.run i)).dial.toEnv⟩) (fun i => (q2 (q30.run i)).stock) q33 q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ tol _ (fun i => q4 (q30.run i)) q36 (Rep.reidx q5 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.2) q38 _ a _ q31 q37 q32 :);
        have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q39 :); have q51 := (fun (q41 : Reidx q30.stage) (q42 : ∀ (i : ShelfModel.Sample), Housing.Ready (q2 (q30.run (q41.run i))).dial.toEnv
        (q2 (q30.run (q41.run i))).stock (q4 (q30.run (q41.run i))) (q31 (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q30.run (q41.run i))).dial.toEnv)
        (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q13) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ z.p _
        (Rep.reidx q3 q30) q41))) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q30.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx
        (Rep.reidx q3 q30) q41) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q44 :); have q46 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
        Housing.Stock ρ.2.d) q27 q26 (stock z) (fun i => ⟨PUnit.unit, (q2 (q30.run (q41.run i))).dial.toEnv⟩) (fun i => (q2 (q30.run (q41.run i))).stock) q43 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Housing.Stock.Table ρ.2) q38 _ a _ (fun i => q31 (q41.run i)) q46 (@Rep.reidx _ _ _ a q31 q32 q41) :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q47 :); have q50 := (Transfer.finish
        (Valid z a) _ q48 (fun (q49 : ShelfModel.Sample) => q0 _ (q42 q49)) :); (Transfer.doneBase q41.stage _ q50 :) :); (Transfer.dischargeProof _ _ _ h _ q40 q51 :) :); (Transfer.discharge _ _ (Table z) _ _ q29 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q55 :)
      exact Transfer.doneClose _ _ q57); clear tol a h; intro capture tol a h); exact h.gate

def U : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => (delta% ρ.2).U) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
def Mark : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script (delta% ρ.2).toProgram)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
  (delta% z.1))

def full : z.Mark := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script (delta% ρ.2).toProgram)) (fun ρ => Script.Mark.mask none) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1)) (Mark z) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Production)
                            (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Script.Mark.mask none) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Mark z) (fun i =>
                            ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q7 :)
                          exact Transfer.doneClose _ _ q9))
def mask (u : z.U) : z.Mark := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × (delta% ρ.2).U) (fun ρ => Script.Mark (Program.script (delta% (delta% ρ.1).2).toProgram)) (fun ρ => Script.Mark.mask (some (delta% ρ.2)))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => (delta% ρ.2).U) (U z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) u) (Mark z) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                      (q4.run i)).U) (q6 : Rep q4.stage u q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (U z) _ u _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark
                                      (Program.script ρ.2.toProgram)) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Production) × ρ.2.U) (fun ρ => Script.Mark (Program.script ρ.1.2.toProgram)) (fun ρ =>
                                      Script.Mark.mask (some ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => ρ.2.U) (U z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) u)
                                      (Mark z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (U z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q13 :)
                                    exact Transfer.doneClose _ _ q15))
def gate (a : z.Table) : z.Mark := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Housing.Stock.Table (delta% ρ.2).stock) (fun ρ => Script.Mark (Program.script (delta% (delta% ρ.1).2).toProgram)) (fun ρ => Script.Mark.gate
  (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Table (delta% ρ.2).stock) (Table z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) a)
  (Mark z) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q4 z.p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                          (fixed Production) _ z.p _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q7
                                          (@Transfer.tr_std q4 Type Housing.Env) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Production) q9 :)
                                        have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Production) (q17 : Rep q15 z.p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                          (fixed Production) _ z.p _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _ (Housing.Stencil.Stocks
                                          (env z)) _ q18 (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15) (@Transfer.Prog.rep_read q15 _ _ _ _ _
                                          (Transfer.doneClose _ _ q11) _ q18))) :); (Transfer.doneBase q15 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Production) q20 :)
                                        have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                          (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _
                                          (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q13 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (Transfer.doneClose _ _ q22) _ q12 :); have q24 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.readType
                                          ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)))
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q14 q23 :);
                                          have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q24 :); have q33 := (fun (q26 : Reidx q1) (q27 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2
                                          (q26.run i)).stock) (q28 : Rep q26.stage a q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q26.run i))
                                          (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q3 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2.stock) (Table z) _ a _ q27 q29 q28 :);
                                          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) _ _ q29 :); have q32 := (@Transfer.Prog.fits q26.stage
                                          ((ρ : (_ : PUnit.{1}) × Production) × Housing.Stock.Table ρ.2.stock) (fun ρ => Script.Mark (Program.script ρ.1.2.toProgram)) (fun ρ => Script.Mark.gate ρ.2) (Transfer.Prog.push
                                          ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Table ρ.2.stock) (Table z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) a) (Mark z)
                                          (fun i => ⟨⟨PUnit.unit, q2 (q26.run i)⟩, q27 i⟩) q30 q31 :); (Transfer.doneBase q26.stage _ q32 :) :); (Transfer.discharge _ _ (Table z) _ _ q25 q33 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q34 :)
                                        exact Transfer.doneClose _ _ q36))

def rate (x : z.Mark) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script (delta% ρ.2).toProgram)) (fun ρ => ℝ) (fun ρ => (Production.frame (delta% (delta% ρ.1).2)).rate (Catalog.Slot.key
  (Script.Key.mark (delta% ρ.2)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script (delta% ρ.2).toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1)) x) (fixed ℝ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Script.Mark
                                     (Program.script (q2 (q4.run i)).toProgram)) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                     (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q5 q7 q6 :);
                                     have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Production.frame ρ.1.2).rate (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :);
                                     (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                                   exact Transfer.doneClose _ _ q14))
def cost (x : z.Mark) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script (delta% ρ.2).toProgram)) (fun ρ => ℝ) (fun ρ => (Production.frame (delta% (delta% ρ.1).2)).cost (Catalog.Slot.key
  (Script.Key.mark (delta% ρ.2)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script (delta% ρ.2).toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1)) x) (fixed ℝ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Script.Mark
                                     (Program.script (q2 (q4.run i)).toProgram)) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                     (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q5 q7 q6 :);
                                     have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Production.frame ρ.1.2).cost (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :);
                                     (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                                   exact Transfer.doneClose _ _ q14))

theorem rate_gate (a) : z.rate (z.gate a) = z.volume := by
  (suffices q0 : ∀ (P : Production) (a : Housing.Stock.Table P.stock), (Production.frame P).rate (Catalog.Slot.key (Script.Key.mark (Script.Mark.gate a))) = Shape.vol (Scenery.Stereo P.toScenery (Production.shard P)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q9 (@Transfer.tr_std q6 Type Housing.Env) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
      have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _ (Housing.Stencil.Stocks (env z)) _ q20 (@Transfer.Prog.rep_readType q17 _ _ _ _
        (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17) (@Transfer.Prog.rep_read q17 _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q20))) :); (Transfer.doneBase q17 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
      let q26 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z))
      have q45 := fun (q32 : ShelfModel.Stage) => have q43 := (fun (q33 : ShelfModel.Sample → Production) (q34 : Rep q32 z.p q33) => have q41 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q33
        (q35.run i)).toProgram)) (q37 : Rep q35.stage (gate z a) q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q33 (q35.run i)) (@Transfer.Prog.models_empty q35.stage)
        (Rep.reidx q34 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ (gate z a) _ q36 q38 q37 :); have q40 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Production.frame ρ.1.2).rate (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q39 (@Transfer.tr_std q35.stage Type ℝ) :); (Transfer.doneBase q35.stage _ q40 :) :); (Transfer.discharge _ _ (Mark z) _ _
        (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ z.p _ q33 (@Transfer.Prog.models_empty q32) q34)) q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Production) q43 :)
      have q66 := fun (q47 : ShelfModel.Stage) => have q64 := (fun (q48 : ShelfModel.Sample → Production) (q49 : Rep q47 z.p q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q48
        (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i =>
        (q48 i).dial.toEnv) (@Transfer.Prog.models_empty q47) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q50 :); have q54 := (@Transfer.Prog.models_push q47 ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
        Housing.Stock ρ.2.d) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q48 i).dial.toEnv⟩) (fun i => (q48 i).stock) q52 q53 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q54 :); have q63 := (fun (q56 : Reidx q47) (q57 : (i : ShelfModel.Sample) → Housing.Stock.Table (q48 (q56.run i)).stock) (q58 : Rep q56.stage a q57) =>
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q48 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q49 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Housing.Stock.Table ρ.2.stock) (Table z) _ a _ q57 q59 q58 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) _ _ q59 :); have q62 := (@Transfer.Prog.fits q56.stage
        ((ρ : (_ : PUnit.{1}) × Production) × Housing.Stock.Table ρ.2.stock) (fun ρ => Script.Mark (Program.script ρ.1.2.toProgram)) (fun ρ => Script.Mark.gate ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Housing.Stock.Table ρ.2.stock) (Table z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) a) (Mark z) (fun i => ⟨⟨PUnit.unit, q48 (q56.run i)⟩, q57 i⟩) q60 q61 :);
        (Transfer.doneBase q56.stage _ q62 :) :); (Transfer.discharge _ _ (Table z) _ _ q55 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Production) q64 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q76 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv) (@Transfer.Prog.models_empty q4.stage) q15 :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q27 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q26
        (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q16 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q27 :); have q75 := (fun (q29 : Reidx q4.stage) (q30 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q4.run (q29.run i))).stock)
        (q31 : Rep q29.stage a q30) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
        (Rep.reidx q3 q4) q29) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q30 q46 q31) :); have q68 := (@Transfer.Prog.models_push q29.stage
        ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (gate z a) (fun i => ⟨PUnit.unit, q2
        (q4.run (q29.run i))⟩) (fun i => Script.Mark.gate (q30 i)) q46 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (volume._proof_1 z) _ q46 :);
        have q71 := (Transfer.tr_eq _ _ (rate z (gate z a)) (volume z) _ _ q69 q70 :); have q73 := (fun (q72 : ShelfModel.Sample) => q0 (q2 (q4.run (q29.run q72))) (q30 q72) :); (Transfer.doneBase q29.stage _
        (Transfer.finish _ _ q71 q73) :) :); (Transfer.discharge _ _ (Table z) _ _ q28 q75 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q78 :)
      exact Transfer.doneClose _ _ q80); clear a; intro P a); exact P.cast.quality.gate_rate _

theorem cost_gate (a) : z.cost (z.gate a) = 0 := by (suffices q0 : ∀ (P : Production) (a : Housing.Stock.Table P.stock), (Production.frame P).cost (Catalog.Slot.key (Script.Key.mark (Script.Mark.gate a))) = 0 from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                          (fixed Production) _ z.p _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q9
                                                          (@Transfer.tr_std q6 Type Housing.Env) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
                                                        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Production) (fixed Production) _ z.p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _
                                                          (Housing.Stencil.Stocks (env z)) _ q20 (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17)
                                                          (@Transfer.Prog.rep_read q17 _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q20))) :); (Transfer.doneBase q17 _ q21 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
                                                        let q26 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env)
                                                          (fixed Housing.Env) Transfer.Prog.empty (env z))
                                                        have q45 := fun (q32 : ShelfModel.Stage) => have q43 := (fun (q33 : ShelfModel.Sample → Production) (q34 : Rep q32 z.p q33) => have q41 := (fun (q35 : Reidx q32)
                                                          (q36 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q33 (q35.run i)).toProgram)) (q37 : Rep q35.stage (gate z a) q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Production) (fixed Production) _ z.p _ (fun i => q33 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q34 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ (gate z a) _ q36 q38 q37 :); have q40 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Production.frame ρ.1.2).cost
                                                          (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q39 (@Transfer.tr_std q35.stage Type ℝ) :); (Transfer.doneBase q35.stage _ q40 :) :); (Transfer.discharge _ _ (Mark z) _ _
                                                          (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ z.p _ q33 (@Transfer.Prog.models_empty q32) q34)) q41 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Production) q43 :)
                                                        have q66 := fun (q47 : ShelfModel.Stage) => have q64 := (fun (q48 : ShelfModel.Sample → Production) (q49 : Rep q47 z.p q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Production) (fixed Production) _ z.p _ q48 (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q50 :);
                                                          have q52 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q48 i).dial.toEnv) (@Transfer.Prog.models_empty q47) q51 :);
                                                          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q50 :); have q54 := (@Transfer.Prog.models_push q47 ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                          Housing.Stock ρ.2.d) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q48 i).dial.toEnv⟩)
                                                          (fun i => (q48 i).stock) q52 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q54 :); have q63 := (fun (q56 : Reidx q47)
                                                          (q57 : (i : ShelfModel.Sample) → Housing.Stock.Table (q48 (q56.run i)).stock) (q58 : Rep q56.stage a q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                          (fixed Production) _ z.p _ (fun i => q48 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q49 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Housing.Stock.Table ρ.2.stock) (Table z) _ a _ q57 q59 q58 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) _ _ q59 :);
                                                          have q62 := (@Transfer.Prog.fits q56.stage ((ρ : (_ : PUnit.{1}) × Production) × Housing.Stock.Table ρ.2.stock) (fun ρ => Script.Mark (Program.script ρ.1.2.toProgram)) (fun ρ =>
                                                          Script.Mark.gate ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Table ρ.2.stock) (Table z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                                          (fixed Production) Transfer.Prog.empty z.p) a) (Mark z) (fun i => ⟨⟨PUnit.unit, q48 (q56.run i)⟩, q57 i⟩) q60 q61 :); (Transfer.doneBase q56.stage _ q62 :) :);
                                                          (Transfer.discharge _ _ (Table z) _ _ q55 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Production) q64 :)
                                                        have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q75 := (fun (q4 : Reidx q1)
                                                          (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                                          have q16 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv) (@Transfer.Prog.models_empty q4.stage) q15 :);
                                                          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q27 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                          Housing.Stock ρ.2.d) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2
                                                          (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q16 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q27 :); have q74 := (fun
                                                          (q29 : Reidx q4.stage) (q30 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q4.run (q29.run i))).stock) (q31 : Rep q29.stage a q30) => have q46 := (Transfer.Prog.models_push _
                                                          (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q4) q29) :);
                                                          have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q30 q46 q31) :);
                                                          have q68 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z)
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (gate z a) (fun i => ⟨PUnit.unit, q2 (q4.run (q29.run i))⟩) (fun i => Script.Mark.gate
                                                          (q30 i)) q46 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q68 :); have q70 := (Transfer.tr_eq _ _ (cost z (gate z a)) _ _ _ q69
                                                          (@Transfer.tr_std q29.stage ℝ 0) :); have q72 := (fun (q71 : ShelfModel.Sample) => q0 (q2 (q4.run (q29.run q71))) (q30 q71) :); (Transfer.doneBase q29.stage _
                                                          (Transfer.finish _ _ q70 q72) :) :); (Transfer.discharge _ _ (Table z) _ _ q28 q74 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q75 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q77 :)
                                                        exact Transfer.doneClose _ _ q79); clear a; intro P a); exact P.cast.quality.gate_cost _

theorem rate_full : z.rate z.full = z.volume+z.volume := by
  (suffices q0 : ∀ (P : Production), (Production.frame P).rate (Catalog.Slot.key (Script.Key.mark (Script.Mark.mask none))) = Shape.vol (Scenery.Stereo P.toScenery (Production.shard P)) + Shape.vol (Scenery.Stereo P.toScenery
     (Production.shard P)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q6 : ShelfModel.Stage) => have q17 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q15 := (fun (q9 : Reidx q6) (q10 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q7
        (q9.run i)).toProgram)) (q11 : Rep q9.stage (full z) q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q7 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
        (Rep.reidx q8 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ (full z) _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Production.frame ρ.1.2).rate (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q13 (@Transfer.tr_std q9.stage Type ℝ) :); (Transfer.doneBase q9.stage _ q14 :) :); (Transfer.discharge _ _ (Mark z) _ _
        (@Transfer.Prog.rep_readType q6 _ _ _ _ (@Transfer.Prog.models_push q6 (PUnit.{1}) _ _ _ z.p _ q7 (@Transfer.Prog.models_empty q6) q8)) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q17 :)
      have q29 := fun (q21 : ShelfModel.Stage) => have q27 := (fun (q22 : ShelfModel.Sample → Production) (q23 : Rep q21 z.p q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) _ _ q24 :); have q26 := (@Transfer.Prog.fits q21 ((_ : PUnit.{1}) × Production) (fun ρ =>
        Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Script.Mark.mask none) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Mark z) (fun i => ⟨PUnit.unit, q22 i⟩) q24 q25 :);
        (Transfer.doneBase q21 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Production) q27 :)
      have q33 := @instAddHy._proof_1 ℝ Real.instAdd (volume z) (volume z)
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q41 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q29) _ q20 :); have q31 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) (fixed Production) Transfer.Prog.empty z.p) (full z) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Script.Mark.mask none) q20 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q19) _ q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (volume._proof_1 z) _ q20 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (volume z) _ (fun i => Shape.vol (Scenery.Stereo
        (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i))))) (@Transfer.Prog.models_empty q4.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (volume z) _ (fun i => Shape.vol (Scenery.Stereo (q2
        (q4.run i)).toScenery (Production.shard (q2 (q4.run i))))) q35 q34 :); have q37 := (Transfer.tr_eq _ _ (rate z (full z)) _ _ _ q32 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q36) :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2
        (q4.run q38)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q43 :)
      exact Transfer.doneClose _ _ q45); intro P)
  exact P.cast.quality.fresh_rate.trans (Shape.vol_prod ..)

theorem cost_full : z.cost z.full = 0 := by (suffices q0 : ∀ (P : Production), (Production.frame P).cost (Catalog.Slot.key (Script.Key.mark (Script.Mark.mask none))) = 0 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q19 := fun (q6 : ShelfModel.Stage) => have q17 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q15 := (fun (q9 : Reidx q6)
                                                  (q10 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q7 (q9.run i)).toProgram)) (q11 : Rep q9.stage (full z) q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                  (fixed Production) _ z.p _ (fun i => q7 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q8 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark
                                                  (Program.script ρ.2.toProgram)) (Mark z) _ (full z) _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Production.frame ρ.1.2).cost (Catalog.Slot.key
                                                  (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q13 (@Transfer.tr_std q9.stage Type ℝ) :); (Transfer.doneBase q9.stage _ q14 :) :); (Transfer.discharge _ _ (Mark z) _ _
                                                  (@Transfer.Prog.rep_readType q6 _ _ _ _ (@Transfer.Prog.models_push q6 (PUnit.{1}) _ _ _ z.p _ q7 (@Transfer.Prog.models_empty q6) q8)) q15 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q17 :)
                                                have q29 := fun (q21 : ShelfModel.Stage) => have q27 := (fun (q22 : ShelfModel.Sample → Production) (q23 : Rep q21 z.p q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                  (fixed Production) _ z.p _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) _ _ q24 :);
                                                  have q26 := (@Transfer.Prog.fits q21 ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Script.Mark.mask none)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Mark z) (fun i => ⟨PUnit.unit, q22 i⟩) q24 q25 :); (Transfer.doneBase q21 _ q26 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Production) q27 :)
                                                have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q37 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                                  (q4.run i) = q2 (q4.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                  (Rep.reidx q3 q4) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q20 :); have q31 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Production)
                                                  (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (full z) (fun i =>
                                                  ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Script.Mark.mask none) q20 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q31 :); have q33 := (Transfer.tr_eq _ _
                                                  (cost z (full z)) _ _ _ q32 (@Transfer.tr_std q4.stage ℝ 0) :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 (q2 (q4.run q34)) :); (Transfer.doneBase q4.stage _
                                                  (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q37 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q39 :)
                                                exact Transfer.doneClose _ _ q41); intro P); exact P.cast.quality.fresh_cost

def Limit (u : z.U) (b : ℝˢ) :=
  Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Production) × (delta% ρ.2).U) × ℝ) (fun ρ => Theater.Limit (Program.script (delta% (delta% (delta% ρ.1).1).2).toProgram).toTheater (Production.shard (delta% (delta% (delta% ρ.1).1).2))
    ((Program.script (delta% (delta% (delta% ρ.1).1).2).toProgram).item (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × (delta% ρ.2).U) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => (delta% ρ.2).U) (U z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) u) b)

/-- Eligible to use the preservation lemma for all keys. -/
def Sharp (u : z.U) :=
  ∃ b, z.Limit u b ∧ b ≤ₐ[z.G.v] z.rate (z.mask u)

variable [z.Airy]

set_option allowUnsafeReducibility true
attribute [local reducible] padWire FQ.Input.pair FQ.Input.pairShape FQ.Input.reg

def slot (s : z.Scalar) : z.input.sig.Arr z.padWire z.padWire :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Housing.Stock.Scalar (delta% ρ.2).stock) (fun ρ => Shape.Hom (Stage.S (Scenery.stage (delta% (delta% ρ.1).2).toScenery) (Production.shard (delta% (delta% ρ.1).2))) (Stage.S
    (Scenery.stage (delta% (delta% ρ.1).2).toScenery) (Production.shard (delta% (delta% ρ.1).2)))) (fun ρ => Stage.slotMul (Scenery.stage (delta% (delta% ρ.1).2).toScenery) (Production.shard (delta% (delta% ρ.1).2)) (delta% ρ.2))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Scalar (delta% ρ.2).stock) (Scalar z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) s) (FQ.Input.Map
    (input z) (padWire z) (padWire z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q4 := fixed Production
       have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Production) (q7 : Rep q5 z.p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q6
         (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q8 (@Transfer.tr_std q5 Type Housing.Env) :); (Transfer.doneBase q5 _ q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Production) q10 :)
       have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Production) (q18 : Rep q16 z.p q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q17
         (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _ (Housing.Stencil.Stocks (env z)) _ q19 (@Transfer.Prog.rep_readType q16 _ _ _ _
         (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16) (@Transfer.Prog.rep_read q16 _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q19))) :); (Transfer.doneBase q16 _ q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Production) q21 :)
       have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i =>
         (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q14 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q13 :); have q25 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
         Housing.Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q15 q24 :);
         have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q25 :); have q40 := (fun (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q27.run i)).stock)
         (q29 : Rep q27.stage s q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :);
         have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q27.run i)))
         (@Transfer.Prog.models_empty q27.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :);
         have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2
         (q27.run i)).toScenery (Production.shard (q2 (q27.run i)))) q32 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2
         (q27.run i)).toScenery (Production.shard (q2 (q27.run i)))) q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
         Housing.Stock.Scalar ρ.2.stock) (Scalar z) _ s _ q28 q33 q29 :); have q39 := (@Transfer.Prog.fits q27.stage ((ρ : (_ : PUnit.{1}) × Production) × Housing.Stock.Scalar ρ.2.stock) (fun ρ => Shape.Hom (Stage.S
         (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Stage.S (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))) (fun ρ => Stage.slotMul (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Scalar ρ.2.stock) (Scalar z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) s) (FQ.Input.Map (input z) (padWire z) (padWire z)) (fun i =>
         ⟨⟨PUnit.unit, q2 (q27.run i)⟩, q28 i⟩) q38 q37 :); (Transfer.doneBase q27.stage _ q39 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q26 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q41 :)
       exact Transfer.doneClose _ _ q43))

abbrev pairWire := z.input.pair z.padWire z.padWire

/-- Single mark primitive. -/
def note (x : z.Mark) : z.input.Ore z.pairWire :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script (delta% ρ.2).toProgram)) (fun ρ => Bundle (Script.cat (Program.script (delta% (delta% ρ.1).2).toProgram) (Production.shard (delta% (delta% ρ.1).2)))
    (Stage.Pair (Program.script (delta% (delta% ρ.1).2).toProgram).toStage (Production.shard (delta% (delta% ρ.1).2)))) (fun ρ => Script.note (Program.script (delta% (delta% ρ.1).2).toProgram) (Production.shard (delta% (delta% ρ.1).2))
    (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script (delta% ρ.2).toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
    (delta% z.1)) x) (FQ.Input.Ore (input z) (pairWire z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q10 := (padWire z).val
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q2
         (q4.run i)).toProgram)) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run i)))
         (@Transfer.Prog.models_empty q4.stage) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ q10 _ (fun i => Scenery.Stereo (q2 (q4.run i)).toScenery
         (Production.shard (q2 (q4.run i)))) q9 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) _ q10 _ (fun i => Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2
         (q4.run i)))) q13 q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 (input z) q10 q10) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _
         ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) (Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i))))) q9 q15 :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q5 q11 q6 :);
         have q19 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Bundle (Script.cat (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2)) (Stage.Pair
         (Program.script ρ.1.2.toProgram).toStage (Production.shard ρ.1.2))) (fun ρ => Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark
         (Program.script ρ.2.toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) x) (FQ.Input.Ore (input z) (pairWire z)) (fun i => ⟨⟨PUnit.unit, q2
         (q4.run i)⟩, q5 i⟩) q18 q17 :); (Transfer.doneBase q4.stage _ q19 :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2
         (@Transfer.Prog.models_empty q1) q3)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q22 :)
       exact Transfer.doneClose _ _ q24))

theorem fine_note (x) : z.input.Fine (z.note x) := by
  have : z.input.countOre (z.note x) = 1 := by
    (suffices q0 : ∀ (P : Production), ∀ (x5 : Script.Mark (Program.script P.toProgram)), @Eq ℝ (@Nat.cast ℝ _ (@SlotList.size ((Production.frame P).C.Key) ((Script.note (Program.script P.toProgram) (Production.shard P) x5).l))) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q9 := input z
        have q10 := @FQ.Input.countOre._proof_1 q9 (pairWire z) (note z x)
        let q14 := FQ.Input.shapes q9
        let q15 := (padWire z).val
        have q41 := fun (q22 : ShelfModel.Stage) => have q39 := (fun (q23 : ShelfModel.Sample → Production) (q24 : Rep q22 z.p q23) => have q37 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q23
          (q25.run i)).toProgram)) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q23 (q25.run i))) (@Transfer.Prog.models_empty q25.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) q28 (@Transfer.Prog.rep_read _ _ _ _ _ q14
          (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) q29 (@Transfer.Prog.rep_read _ _ _ _ _ q14 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q15 q15) _ q30 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) (Scenery.Stereo (q23
          (q25.run i)).toScenery (Production.shard (q23 (q25.run i))))) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram))
          (Mark z) _ x _ q26 q34 q27 :); have q36 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Bundle (Script.cat (Program.script ρ.1.2.toProgram)
          (Production.shard ρ.1.2)) (Stage.Pair (Program.script ρ.1.2.toProgram).toStage (Production.shard ρ.1.2))) (fun ρ => Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) x) (FQ.Input.Ore q9 (pairWire z))
          (fun i => ⟨⟨PUnit.unit, q23 (q25.run i)⟩, q26 i⟩) q35 q33 :); (Transfer.doneBase q25.stage _ q36 :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22
          (PUnit.{1}) _ _ _ z.p _ q23 (@Transfer.Prog.models_empty q22) q24)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Production) q39 :)
        have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q51 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q49 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q2 (q4.run (q6.run i))).toProgram)) (q8 : Rep q6.stage x q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q2 (q4.run (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q12 :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (padWire._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) q13 q17 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) q18 q17 :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q15 q15) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q2
          (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i)))))) q13 q20 :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q7 q16 q8 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q44 := (@Transfer.Prog.models_push q6.stage
          ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (FQ.Input.Ore q9 (pairWire z)) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) (pairWire z).val) (note z x) (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q6.run i)))⟩, Shape.prod (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard
          (q2 (q4.run (q6.run i))))) (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i)))))⟩) (fun i => Script.note (Program.script (q2 (q4.run (q6.run i))).toProgram) (Production.shard (q2 (q4.run
          (q6.run i)))) (q7 i)) q21 q43 :); have q45 := (Transfer.tr_eq _ _ (FQ.Input.countOre q9 (note z x)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q44) (@Transfer.tr_std q6.stage ℝ 1) :); have q47 := (fun
          (q46 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run q46))) (q7 q46) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q49 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q51 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q53 :)
        exact Transfer.doneClose _ _ q55); clear x; intro P x); simp [Script.note,Bundle.single,SlotList.ofFamily,SlotList.single,SlotList.size]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => FQ.Input.countOre (input z) (note z x)) fun h => Tropic.Op.sub q4 (FQ.Input.countOre (input z) (note z x)) q5) }) 2
     (Tropic.Op.sub q4 (FQ.Input.countOre (input z) (note z x)) q5) 7 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => FQ.Input.countOre (input z) (note z x)) fun h => Tropic.Op.sub q4 (FQ.Input.countOre (input z)
     (note z x)) q5) }) 0 q5 7 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => FQ.Input.countOre (input z) (note z x)) fun h => Tropic.Op.sub q4 (FQ.Input.countOre (input z) (note z x)) q5) }) 1
     (FQ.Input.countOre (input z) (note z x)) 7 rfl rfl
   have q12 := Tropic.Op.subRow q4 (FQ.Input.countOre (input z) (note z x)) q5
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
   have q14 := Tropic.Lin.ofZero _ _ false (FQ.Input.countOre (input z) (note z x)) _ q13
   have q15 := @Iff.mp (FQ.Input.countOre (input z) (note z x) = 1) (Tropic.Good q4 false false (Tropic.Op.sub q4 (FQ.Input.countOre (input z) (note z x)) q5)) (@Tropic.Op.eqSub q4 _ q5) this
   have q16 := Tropic.Lin.ofGood _ _ _ (FQ.Input.countOre (input z) (note z x)) _ _ _ q9 q15
   have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => FQ.Input.countOre (input z) (note z x)) fun h => Tropic.Op.sub q4 (FQ.Input.countOre (input z) (note z x)) q5) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 1))))) 7 rfl rfl
   have q24 := fun (q1 : ¬FQ.Input.Fine (input z) (note z x)) => have q19 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (FQ.Input.countOre (input z) (note z x)) q5) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) (Tropic.Pack.spot (Nat.pow 7 2)) q16 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0
     (@Tropic.checked q4 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q4 _ _ q5 q1) :) :); have q20 := (Tropic.Step.cmp_z q4 (Scale.v (input z).G) (FQ.Input.countOre (input z) (note z x)) q5 q1 :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10
     (Classical.byContradiction q19) q20 (Tropic.Mag.twoMark q4 (Scale.v (input z).G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q7 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
   exact Classical.byContradiction q24)

theorem norm_note (x) : z.input.normOre (z.note x) = z.rate x := by
  (suffices q0 : ∀ (P : Production) (x : Script.Mark (Program.script P.toProgram)), FQ.Frame.normOre (Production.frame P) (a := Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))
     (Script.note (Program.script P.toProgram) (Production.shard P) x) = (Production.frame P).rate (Catalog.Slot.key (Script.Key.mark x)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q9 := input z
      have q10 := @FQ.Input.normOre._proof_1 q9 (pairWire z) (note z x)
      let q14 := FQ.Input.shapes q9
      let q15 := (padWire z).val
      have q41 := fun (q22 : ShelfModel.Stage) => have q39 := (fun (q23 : ShelfModel.Sample → Production) (q24 : Rep q22 z.p q23) => have q37 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q23
        (q25.run i)).toProgram)) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q23 (q25.run i))) (@Transfer.Prog.models_empty q25.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) q28 (@Transfer.Prog.rep_read _ _ _ _ _ q14 (padWire._proof_1 z) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ q15 _ (fun i =>
        Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) q29 (@Transfer.Prog.rep_read _ _ _ _ _ q14 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q15 q15) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q14 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) (Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23
        (q25.run i))))) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q23 (q25.run i))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q26 q34 q27 :); have q36 := (@Transfer.Prog.fits q25.stage
        ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Bundle (Script.cat (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2)) (Stage.Pair (Program.script ρ.1.2.toProgram).toStage
        (Production.shard ρ.1.2))) (fun ρ => Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) x) (FQ.Input.Ore q9 (pairWire z)) (fun i => ⟨⟨PUnit.unit, q23 (q25.run i)⟩, q26 i⟩) q35 q33 :);
        (Transfer.doneBase q25.stage _ q36 :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ z.p _ q23 (@Transfer.Prog.models_empty q22) q24)) q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Production) q39 :)
      have q58 := fun (q45 : ShelfModel.Stage) => have q56 := (fun (q46 : ShelfModel.Sample → Production) (q47 : Rep q45 z.p q46) => have q54 := (fun (q48 : Reidx q45) (q49 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q46
        (q48.run i)).toProgram)) (q50 : Rep q48.stage x q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q46 (q48.run i)) (@Transfer.Prog.models_empty q48.stage)
        (Rep.reidx q47 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Production.frame ρ.1.2).rate (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q52 (@Transfer.tr_std q48.stage Type ℝ) :); (Transfer.doneBase q48.stage _ q53 :) :); (Transfer.discharge _ _ (Mark z) _ _
        (@Transfer.Prog.rep_readType q45 _ _ _ _ (@Transfer.Prog.models_push q45 (PUnit.{1}) _ _ _ z.p _ q46 (@Transfer.Prog.models_empty q45) q47)) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Production) q56 :)
      have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q66 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q64 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q2 (q4.run (q6.run i))).toProgram)) (q8 : Rep q6.stage x q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q2 (q4.run (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q12 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (padWire._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) q13 q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) q18 q17 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q15 q15) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q2
        (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i)))))) q13 q20 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q7 q16 q8 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q44 := (@Transfer.Prog.models_push q6.stage
        ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (FQ.Input.Ore q9 (pairWire z)) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) (pairWire z).val) (note z x) (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q6.run i)))⟩, Shape.prod (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard
        (q2 (q4.run (q6.run i))))) (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i)))))⟩) (fun i => Script.note (Program.script (q2 (q4.run (q6.run i))).toProgram) (Production.shard (q2 (q4.run
        (q6.run i)))) (q7 i)) q21 q43 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q42 :); have q60 := (Transfer.tr_eq _ _ (FQ.Input.normOre q9 (note z x)) (rate z x) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q44) q59 :); have q62 := (fun (q61 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run q61))) (q7 q61) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q60 q62) :) :); (Transfer.discharge _ _
        (Mark z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q64 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q68 :)
      exact Transfer.doneClose _ _ q70); clear x; intro P x); simp [FQ.Frame.normOre,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]

theorem fee_note (x) : z.input.feeOre (z.note x) = z.cost x := by
  (suffices q0 : ∀ (P : Production) (x : Script.Mark (Program.script P.toProgram)), FQ.Frame.feeOre (Production.frame P) (a := Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))
     (Script.note (Program.script P.toProgram) (Production.shard P) x) = (Production.frame P).cost (Catalog.Slot.key (Script.Key.mark x)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q9 := input z
      have q10 := @FQ.Input.feeOre._proof_1 q9 (pairWire z) (note z x)
      let q14 := FQ.Input.shapes q9
      let q15 := (padWire z).val
      have q41 := fun (q22 : ShelfModel.Stage) => have q39 := (fun (q23 : ShelfModel.Sample → Production) (q24 : Rep q22 z.p q23) => have q37 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q23
        (q25.run i)).toProgram)) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q23 (q25.run i))) (@Transfer.Prog.models_empty q25.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) q28 (@Transfer.Prog.rep_read _ _ _ _ _ q14 (padWire._proof_1 z) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ q15 _ (fun i =>
        Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) q29 (@Transfer.Prog.rep_read _ _ _ _ _ q14 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q22 _ _ z.p q23 q24 q25))) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q15 q15) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q14 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23 (q25.run i)))) (Scenery.Stereo (q23 (q25.run i)).toScenery (Production.shard (q23
        (q25.run i))))) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q23 (q25.run i))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q26 q34 q27 :); have q36 := (@Transfer.Prog.fits q25.stage
        ((ρ : (_ : PUnit.{1}) × Production) × Script.Mark (Program.script ρ.2.toProgram)) (fun ρ => Bundle (Script.cat (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2)) (Stage.Pair (Program.script ρ.1.2.toProgram).toStage
        (Production.shard ρ.1.2))) (fun ρ => Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) x) (FQ.Input.Ore q9 (pairWire z)) (fun i => ⟨⟨PUnit.unit, q23 (q25.run i)⟩, q26 i⟩) q35 q33 :);
        (Transfer.doneBase q25.stage _ q36 :) :); (Transfer.discharge _ _ (Mark z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ z.p _ q23 (@Transfer.Prog.models_empty q22) q24)) q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Production) q39 :)
      have q58 := fun (q45 : ShelfModel.Stage) => have q56 := (fun (q46 : ShelfModel.Sample → Production) (q47 : Rep q45 z.p q46) => have q54 := (fun (q48 : Reidx q45) (q49 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q46
        (q48.run i)).toProgram)) (q50 : Rep q48.stage x q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q46 (q48.run i)) (@Transfer.Prog.models_empty q48.stage)
        (Rep.reidx q47 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Production.frame ρ.1.2).cost (Catalog.Slot.key (Script.Key.mark ρ.2))) _ (fixed ℝ) _ q52 (@Transfer.tr_std q48.stage Type ℝ) :); (Transfer.doneBase q48.stage _ q53 :) :); (Transfer.discharge _ _ (Mark z) _ _
        (@Transfer.Prog.rep_readType q45 _ _ _ _ (@Transfer.Prog.models_push q45 (PUnit.{1}) _ _ _ z.p _ q46 (@Transfer.Prog.models_empty q45) q47)) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Production) q56 :)
      have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q66 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q64 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Script.Mark (Program.script (q2 (q4.run (q6.run i))).toProgram)) (q8 : Rep q6.stage x q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q2 (q4.run (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q12 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (padWire._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) q13 q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ q15 _ (fun i => Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) q18 q17 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q15 q15) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q2
        (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i))))) (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i)))))) q13 q20 :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) _ x _ q7 q16 q8 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q44 := (@Transfer.Prog.models_push q6.stage
        ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (FQ.Input.Ore q9 (pairWire z)) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) (pairWire z).val) (note z x) (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q6.run i)))⟩, Shape.prod (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard
        (q2 (q4.run (q6.run i))))) (Scenery.Stereo (q2 (q4.run (q6.run i))).toScenery (Production.shard (q2 (q4.run (q6.run i)))))⟩) (fun i => Script.note (Program.script (q2 (q4.run (q6.run i))).toProgram) (Production.shard (q2 (q4.run
        (q6.run i)))) (q7 i)) q21 q43 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q42 :); have q60 := (Transfer.tr_eq _ _ (FQ.Input.feeOre q9 (note z x)) (cost z x) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q44) q59 :); have q62 := (fun (q61 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run q61))) (q7 q61) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q60 q62) :) :); (Transfer.discharge _ _
        (Mark z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q64 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q68 :)
      exact Transfer.doneClose _ _ q70); clear x; intro P x); simp [FQ.Frame.feeOre,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]

end OAI.NumberTheory.EllipticRank.Casting.Performance
