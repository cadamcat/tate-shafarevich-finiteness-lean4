-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Grade
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Collect
public import OAI.NumberTheory.EllipticRank.QBar.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX Classical

namespace Batch

variable (x : Batch (prod a b))

/-- Projection read, cold minus hot at rebate depth. -/
def gap (i : z.loc) :=
  let f := x.scan (snd a b)
  z.G.res z.B * f.h Oracle.master - (f.tap (hot z i) z.B).fare Oracle.master

def gapRead : z.loc ⟶ᵢ Oracle.Read :=
  let f := x.scan (snd a b)
  opack fun i => (f.tap (cold z) z.B).reader - (f.tap (hot z i) z.B).reader

set_option maxHeartbeats 4000000 in
theorem gap_reads (h : x.Ready) (i : z.loc) : Reads z Oracle.master (x.gapRead i) (x.gap i) := by
  let f := x.scan (snd a b)
  rw [show x.gapRead i = (f.tap (cold z) z.B).reader - (f.tap (hot z i) z.B).reader from by
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)) (i : capture.K.V), (fun (i : capture.K.V) => HSub.hSub (α := Oracle.World → ℝ) (fun
       (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) capture.s.B
       (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun
                                                                                                 (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom (LinearMap.snd
       (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) }) (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label
                                                                        (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) }))) fun (w : Oracle.World) =>
       Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) (some i) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) capture.s.B (X := Shot.Dest
       (X := (Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label
                                                                                 (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) })
       (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom
       (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) }))) i = HSub.hSub (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra)
       (book := capture.book) w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) capture.s.B (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
       (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) =>
                                        Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) })
       (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom
                    (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C))
       (capture.reader.table (E := capture.extra) (book := capture.book) w) (some i) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) capture.s.B (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
       (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) =>
                                        Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) })
       (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom
                    (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) })) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Input.shapes z
        let q15 : (Input.Reg z) := prod a b
        have q24 := @ieval._proof_1 (Input.loc z) Oracle.Read (gapRead x) i
        let q37 := stage x
        let q38 := cold z
        let q39 := scan x (snd a b)
        let q40 := Scan.tap q39 q38 (Input.B z)
        let q41 := Reel.reader q40
        let q68 := scans q37
        let q73 := NSA.Arr Oracle.Worlds (fixed ℝ)
        have q86 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q41
        let q91 := Scan.tap f q38 (Input.B z)
        let q92 := hot z i
        let q93 := Scan.tap f q92 (Input.B z)
        have q94 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader q91) (Reel.reader q93)
        have q145 := fun (q1 : ShelfModel.Stage) => have q143 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q141 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q139 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
          (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q137 := (fun (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C) (Shape.prod (q5 (q8.run
          (q18.run i))) (q9 (q18.run i)))) (q20 : Rep q18.stage x q19) => have q135 := (fun (q21 : Reidx q18.stage) (q22 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run (q18.run (q21.run i))))).K.V) (q23 : Rep q21.stage i q22) =>
          have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q18) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q21.run i)))))
          (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _
          (fun i => (q2 (q4.run (q8.run (q18.run (q21.run i))))).K.V) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i =>
          Oracle.World) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type Oracle.World) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q29
          (@Transfer.tr_std q21.stage Type ℝ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Read _ (fun i =>
          Oracle.World → ℝ) q28 q31 :); have q87 : (∀ (q33 : NSA.Obj.El (Input.loc z)) (q34 : Reidx q21.stage) (q35 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).K.V), Rep q34.stage (α := fun
                                          (i : ShelfModel.Sample) => (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).K.V) q33 q35 → Rep q34.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun
                                          (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ).snd (β := fun
                                          (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World)
                                          fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2
                                          (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) none
                                          (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) fun (w : Oracle.World) => Db.fare
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) (some (q35 i)) (Tape.tap
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B
                                          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))).1.1.2 → ℝ) (Transfer.Prog.read
                                          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) => ρ.1.1.2 → ℝ) (fun
                                          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) => HSub.hSub (α := ρ.1.1.2 → ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun
                                          (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) => ρ.1.2 → ℝ) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ) q73 (Transfer.Prog.push PUnit.{1} (fun
                                          (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q41) (Reel.reader (v := hot z q33) (Scan.tap q39 (hot z q33) (Input.B z)))) q73 (q86 (Reel.reader
                                          (v := hot z q33) (Scan.tap q39 (hot z q33) (Input.B z))))) fun (i : ShelfModel.Sample) => HSub.hSub (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) =>
                                          Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ).snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun
                                          (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) none (Tape.tap (α := Catalog.Sym
                                          (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B (X := Shot.Dest
                                          (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) fun (w : Oracle.World) => Db.fare
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) (some (q35 i)) (Tape.tap
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B
                                          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))).1.1.2 → ℝ) (Sigma.mk (β := fun
                                          (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ).snd (β := fun
                                          (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World)
                                          fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2
                                          (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) none
                                          (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) fun (w : Oracle.World) => Db.fare
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) (some (q35 i)) (Tape.tap
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B
                                          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))).1.2 (Sigma.mk (β := fun
                                          (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ).snd (β := fun
                                          (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World)
                                          fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2
                                          (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) none
                                          (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) fun (w : Oracle.World) => Db.fare
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run
                                          (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) (some (q35 i)) (Tape.tap
                                          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B
                                          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
                                          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run
                                                              (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g)
                                                              (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
                                          (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })
                                          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                       (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                       (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                       (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                       (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
                                          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))).2) := (fun (q33 : NSA.Obj.El
          (Input.loc z)) (q34 : Reidx q21.stage) (q35 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).K.V) (q36 : Rep q34.stage q33 q35) => let q42 := (Scan.tap q39 (hot z q33) (Input.B z) :);
          let q43 := (Reel.reader q42 :); have q44 := (@instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q41 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i =>
          Oracle.World) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type Oracle.World) :); have q46 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _
          (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q21) q34 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q21.run (q34.run i))))))
          (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ q25 q34) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q21.run (q34.run i))))) q47 q46 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q21.run (q34.run i)))) q48 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _
          (@Rep.reidx _ q7 _ b.val q9 q10 q18) q21) q34) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _
          (fun i => Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) q47 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q15) _ x _
          (fun i => q19 (q21.run (q34.run i))) q51 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q19 q20 q21) q34) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q15 x) _ q52 :);
          have q54 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37
          (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩) (fun i => Bundle.ctx (q19 (q21.run (q34.run i)))) q47 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q47 :);
          have q56 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) q38 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))⟩, Bundle.ctx (q19 (q21.run (q34.run i)))⟩) (fun i => none) q54 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.B._proof_1 z) _ q47 :); have q58 := (@Transfer.Prog.models_push q34.stage
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩)
          (fun i => none) q47 q55 :); have q59 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38) q37 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))⟩, none⟩) (fun i => Bundle.ctx (q19 (q21.run (q34.run i)))) q58 q53 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.B z) _ (fun i => (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).s.B) q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q21.run (q34.run i)))) q52 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _
          (@Rep.reidx _ q7 _ b.val q9 q10 q18) q21) q34) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q21.run (q34.run i))))) q47 q46 :); have q63 := (Rep.reidx
          (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q21) q34 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q21.run (q34.run i)))) q62 q63 :);
          have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ q64 :); have q66 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z q15 b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ =>
          Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15.val) x) b.val) (snd a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, Shape.prod (q5 (q8.run (q18.run
          (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))⟩, q19 (q21.run (q34.run i))⟩, q9 (q18.run (q21.run (q34.run i)))⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run
          (q18.run (q21.run (q34.run i))))).Sig (q9 (q18.run (q21.run (q34.run i)))).Sig) q61 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q15 x b (snd a b)) _ q66 :);
          have q69 := (@Transfer.Prog.models_push q34.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q68 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38) q37)
          (Input.B z)) q39 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, none⟩, Bundle.ctx (q19 (q21.run (q34.run i)))⟩, (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B⟩) (fun i =>
          { Dest := Shape.Label (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i))))).Sig (q9
          (q18.run (q21.run (q34.run i)))).Sig)) }) q60 q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q37 q39 q38 (Input.B z)) _ q69 :); have q71 := (@Transfer.Prog.models_push q34.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 q38) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) q38) q40 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, Bundle.ctx (q19 (q21.run (q34.run i)))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run
                              (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run
                              (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run
                              (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run
          (q21.run (q34.run i))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                     (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                     (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                     (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                     (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })) q56 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Reel.reader._proof_1 z q37 q38 q40) _ q71 :); have q74 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q41 (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
          (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book)
          (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run
          (q8.run (q18.run (q21.run (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run
                              (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run
                              (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run
                              (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run
          (q21.run (q34.run i))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                     (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                     (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                     (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                     (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) q45 q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.2.K.V) (Input.loc z) _ q33 _ q35 q47 q36 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z q33) _ q75 :); have q77 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q37) (hot z q33) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, Bundle.ctx (q19 (q21.run (q34.run i)))⟩) (fun i => some (q35 i)) q54 q76 :);
          have q78 := (@Scan.tap._proof_1 z q37 q39 (hot z q33) (Input.B z) :); have q79 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) (hot z q33) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩) (fun i => some (q35 i)) q47 q76 :); have q80 := (@Transfer.Prog.models_push q34.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (hot z q33)) q37 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, some (q35 i)⟩) (fun i => Bundle.ctx (q19
          (q21.run (q34.run i)))) q79 q53 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.B z) _ (fun i => (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B) q80 q57 :);
          have q82 := (@Transfer.Prog.models_push q34.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q68 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (hot z q33)) q37)
          (Input.B z)) q39 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, some (q35 i)⟩, Bundle.ctx (q19 (q21.run (q34.run i)))⟩, (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B⟩) (fun i =>
          { Dest := Shape.Label (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i))))).Sig (q9
          (q18.run (q21.run (q34.run i)))).Sig)) }) q81 q67 :); have q83 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
          (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 (hot z q33)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) (hot z q33)) q42 (fun i => ⟨⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q18.run (q21.run (q34.run i)))))⟩, Bundle.ctx (q19 (q21.run (q34.run i)))⟩, some (q35 i)⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label
                                                                             (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run
                                                                             (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label
                                                                             (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) =>
                                                                             Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
          (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe
                                                                                      (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run
                                                                                      (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun
                                                                                      (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run
                                                                                      (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) })) q77 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q82) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37
          (hot z q33) q42) _ q83 :); have q85 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q73
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q41) q43 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i))))
          (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) none
          (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run
          (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run
                              (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run
                              (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run
                              (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run
          (q21.run (q34.run i))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                     (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                     (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run
                                                     (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run
                                                     (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5
          (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).C)) (c := Bundle.ctx (q19 (q21.run (q34.run i)))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).extra)
          (book := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).book) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).reader w) (some (q35 i)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
          (q21.run (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i)))) (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).C)) (Bundle.ctx (q19 (q21.run (q34.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe (F := Shape.Label
                                                                             (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run
                                                                             (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun (x : Shape.Label
                                                                             (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run (q21.run (q34.run i)))))) =>
                                                                             Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
          (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run
          (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i)))), fn := DFunLike.coe
                                                                                      (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run
                                                                                      (q21.run (q34.run i))))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (β := fun
                                                                                      (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run (q34.run i))))) (q9 (q18.run
                                                                                      (q21.run (q34.run i)))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q5 (q8.run (q18.run (q21.run (q34.run i)))))) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q21.run (q34.run i)))))).g) (q9 (q18.run (q21.run (q34.run i))))))) }))) q74 q84 :); (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q85 :) :); have q88 := (opack_rep (Input.loc z) Oracle.Read (fun i =>
          q41 - Reel.reader (Scan.tap q39 (hot z i) (Input.B z))) _ _ (fun (i : ShelfModel.Sample) (i_1 : (q2 (q4.run (q8.run (q18.run (q21.run i))))).K.V) => HSub.hSub (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.fare
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19
          (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table (E := (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) (some i_1) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19
          (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }))) q27 q31 q87 :); have q89 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) Oracle.Read) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Input.loc z)) Oracle.Read) (gapRead x) (fun i => ⟨⟨PUnit.unit, (q2
          (q4.run (q8.run (q18.run (q21.run i))))).K.V⟩, Oracle.World → ℝ⟩) (fun (i : ShelfModel.Sample) (i_1 : (q2 (q4.run (q8.run (q18.run (q21.run i))))).K.V) => HSub.hSub (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.fare
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19
          (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table (E := (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) (some i_1) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19
          (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }))) q32 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q22 q89 q23 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
          (q8.run (q18.run (q21.run i)))) q26 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q21) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
          (q18.run (q21.run i))) q95 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q21) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q96 :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) q26 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q15) _ x _ (fun i => q19 (q21.run i)) q98 (@Rep.reidx _ _ _ x q19 q20 q21) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q15 x) _ q99 :);
          have q101 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q37 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩) (fun i => Bundle.ctx (q19 (q21.run i))) q26 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
          (cold._proof_1 z) _ q26 :); have q103 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) q38 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run
          (q18.run (q21.run i))))⟩, Bundle.ctx (q19 (q21.run i))⟩) (fun i => none) q101 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run (q21.run i)))) q26
          (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q21) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q21.run i))) q104
          (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q21) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q21.run i))) q99 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q18) q21) :); have q108 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z q15 b) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (batches q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15.val) x) b.val) (snd a b)
          (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))⟩, q19 (q21.run i)⟩, q9 (q18.run (q21.run i))⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2
          (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i)))).Sig (q9 (q18.run (q21.run i))).Sig) q107 q106 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q15 x b (snd a b)) _ q108 :);
          have q110 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q2
          (q4.run (q8.run (q18.run (q21.run i))))⟩) (fun i => none) q26 q102 :); have q111 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38) q37 (fun i => ⟨⟨PUnit.unit, q2 (q4.run
          (q8.run (q18.run (q21.run i))))⟩, none⟩) (fun i => Bundle.ctx (q19 (q21.run i))) q110 q100 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.B._proof_1 z) _ q26 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (Input.B z) _ (fun i => (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B) q111 q112 :); have q114 := (@Transfer.Prog.models_push q21.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q68 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q38) q37) (Input.B z)) f (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, none⟩, Bundle.ctx (q19 (q21.run i))⟩, (q2
          (q4.run (q8.run (q18.run (q21.run i))))).s.B⟩) (fun i => { Dest := Shape.Label (q9 (q18.run (q21.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run
          (q21.run i)))).Sig (q9 (q18.run (q21.run i))).Sig)) }) q113 q109 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q37 f q38 (Input.B z)) _ q114 :); have q116 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 q38) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) q38) q91 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, Bundle.ctx (q19 (q21.run i))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                    (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run
                                                    (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label
                                                    (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) })) q103 q115 :);
          have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37 q38 q91) _ q116 :); have q118 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q73
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Reel.reader q91) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19
          (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }))) q29 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ q22 q26 q23 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q119 :);
          have q121 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) q92 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, Bundle.ctx (q19
          (q21.run i))⟩) (fun i => some (q22 i)) q101 q120 :); have q122 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q92 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩) (fun i => some (q22 i)) q26 q120 :); have q123 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q92) q37 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, some (q22 i)⟩) (fun i => Bundle.ctx (q19
          (q21.run i))) q122 q100 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.B z) _ (fun i => (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B) q123 q112 :);
          have q125 := (@Transfer.Prog.models_push q21.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q68 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q92) q37)
          (Input.B z)) f (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, some (q22 i)⟩, Bundle.ctx (q19 (q21.run i))⟩, (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B⟩) (fun i =>
          { Dest := Shape.Label (q9 (q18.run (q21.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i)))).Sig (q9 (q18.run
          (q21.run i))).Sig)) }) q124 q109 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z q37 f q92 (Input.B z)) _ q125 :); have q127 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 q92) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) q92) q93 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q21.run i))))⟩, Bundle.ctx (q19 (q21.run i))⟩, some (q22 i)⟩) (fun (i : ShelfModel.Sample) => Tape.tap
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2
          (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2
                                                                                           (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2
                                                                                           (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                                           (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run
                       (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                       (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) })) q121 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37 q92 q93) _ q127 :); have q129 := (@Transfer.Prog.models_push q21.stage
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q73 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Reel.reader q91)) (Reel.reader q93) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table (E := (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19
          (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }))) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (c := Bundle.ctx (q19 (q21.run i))) (Reader.table
          (E := (q2 (q4.run (q8.run (q18.run (q21.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q21.run i))))).book) (q2 (q4.run (q8.run (q18.run (q21.run i))))).reader w) (some (q22 i)) (Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i))) (q2 (q4.run (q8.run (q18.run (q21.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run (q21.run i))))).C)) (Bundle.ctx (q19 (q21.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9
          (q18.run (q21.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                    (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run
                                                    (q21.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q21.run i)))) (q9 (q18.run (q21.run i))))) => Shape.Label
                                                    (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q21.run i))))).g) (q5 (q8.run (q18.run (q21.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q21.run i))))).g) (q9 (q18.run (q21.run i)))))) }))) q118 q128 :); have q130 := (Transfer.tr_eq _ _
          (ieval (gapRead x) i) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q90) (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q129) :); have q133 := (fun (q131 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run (q18.run (q21.run q131))))) (q5
          (q8.run (q18.run (q21.run q131)))) (q9 (q18.run (q21.run q131))) (q19 (q21.run q131)) (q22 q131) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q130 q133) :) :); (Transfer.discharge _ _ (Input.loc z) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q8) q18))) q135 :) :); (Transfer.discharge _ _
          (batches q15) _ _ q17 q137 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q139 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q141 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q143 :)
        exact Transfer.doneClose _ _ q145); clear x gap_reads h i f; intro capture capture capture x i); rfl]
  exact (f.scaled _ h (by (set_option backward.isDefEq.respectTransparency false in
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := Tropic.Step.one q4
                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                           have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                           let q10 := Tropic.Op.sub q4 q5 (Input.B z)
                           let q11 := Tropic.Op.sub q4 (Input.J z) (Input.l z)
                           let q12 := Tropic.Op.sub q4 (Input.l z) (Input.L z)
                           let q13 := Tropic.Op.sub q4 (Input.B z) (Input.l z)
                           let q14 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.B z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => q10)) (Tropic.fork q4 5
                             (Tropic.fork q4 4 (fun h => q11) fun h => Input.l z) (Tropic.fork q4 6 (fun h => Input.J z) (Tropic.fork q4 7 (fun h => q12) fun h => q13))) }
                           have q15 := Tropic.spot_intro q4 q14 5 (Input.l z) 15 rfl rfl
                           have q16 := Tropic.spot_intro q4 q14 6 (Input.J z) 15 rfl rfl
                           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) _ _ q15 _ _ q16 (Tropic.Op.subRow q4 (Input.J z) (Input.l z))
                           have q18 := Tropic.spot_intro q4 q14 2 (Input.L z) 15 rfl rfl
                           have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) _ _ q18 _ _ q15 (Tropic.Op.subRow q4 (Input.l z) (Input.L z))
                           have q20 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                           have q21 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                           have q22 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Input.J z) (Input.l z)) q21
                           have q23 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) q22
                           have q24 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q23
                           have q25 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                           have q26 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                           have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q31 := Tropic.Step.two q4
                           have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 (Input.J z) q5) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                           have q33 := fun (q28 : Tropic.Good q4 true true (Input.J z)) => have q29 := (Tropic.Step.sign_zero q4 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q28 :); (Tropic.Step.cmp_z _ _ _ _ q32 q29 :)
                           have q35 := fun (q9 : ¬Tropic.Promo q4 true (Input.J z) (Input.L z)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q9)
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q26 :); (Tropic.Lin.finish q4 q14 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
                                                                                             (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0
                                                                                             (@Tropic.checked q4 q14 _ 15 rfl rfl) q33 :)
                           have q36 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q35)
                           have q37 := Tropic.Step.cmp_link _ q31 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q32)
                           have q38 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (And.right q8) q37 (Tropic.Mag.rootMark q4 (Scale.v z.G))
                           have q39 := Tropic.spot_intro q4 q14 1 (Input.B z) 15 rfl rfl
                           have q41 := Tropic.Lin.ofZero _ _ false (Input.B z) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q10 _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl)
                             (@Tropic.Op.subRow q4 q5 _)))
                           have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 (Input.B z))
                           have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) _ _ q15 _ _ q39 (@Tropic.Op.subRow q4 _ _)) _ q19)
                           have q57 := fun (q55 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q55)
                           have q58 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (byContradiction q57)
                           have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q54) (Tropic.Pack.spot (Nat.pow 15 0)) q58
                           have q60 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                           have q61 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q60
                           have q62 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) q61
                           have q63 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                           have q75 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                           have q77 := fun (q1 : ¬Scale.Mod z.G (Input.B z)) => have q44 := (fun (q42 : Tropic.Cmp q4 q31 (Input.B z) q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q14 _ _ q5 _
                             (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ (@Tropic.Mag.weak q4 q14 _ q31 _ _ q39 q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q42 (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.twoMark q4 _))
                             (@Tropic.checked q4 q14 _ 15 rfl rfl)) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q44 :); have q48 := (Tropic.Step.cmp_z q4 (Scale.v z.G)
                             (Input.B z) q5 q1 :); have q50 := (fun (q40 : ¬Tropic.Cmp q4 q31 (Input.B z) q10) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) q40 :);
                             have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q45 (Tropic.Pack.spot (Nat.pow 15 3)) q46 :); (Tropic.Lin.finish q4 q14 false (Input.B z) true (Tropic.Pack.spot
                             (Nat.pow 15 1)) q39 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0
                             (@Tropic.checked q4 q14 _ 15 rfl rfl) q48 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) (byContradiction q50) q48 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                             have q69 := (fun (q66 : Tropic.Good q4 true false q10) => have q67 := (Tropic.Step.sign_zero _ _ q66 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q5 _) (@And.left _ _ (@Input.d_size z))) :); (Tropic.Step.cmp_link _ _ _ _
                             (byContradiction q50) q48 q67 :) :); have q71 := (fun (q52 : ¬Tropic.Cmp q4 q31 q10 (Input.L z)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 15 8))) q62 _ q64 :); (Tropic.Lin.finish q4 q14 true q10 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                             (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0
                             (@Tropic.checked q4 q14 _ 15 rfl rfl) q69 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q48 :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q18 (byContradiction q71) q72 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q74 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q51 _ q73) :);
                             have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
                           exact byContradiction q77)) (by (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                            have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z)) (Tropic.fork q3 1 (fun h => Input.B z) fun h =>
                                                              Tropic.Step.one q3) }) 0 (Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z)) 7 rfl rfl
                                                            have q5 := Tropic.Op.leSub q3 (Tropic.Step.one q3) (Input.B z)
                                                            have q6 := @Iff.mp (1 ≤ Input.B z) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z))) q5 (@And.left _ _ (@Input.d_size z))
                                                            have q7 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q3) _ _ _ q4 q6
                                                            have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z)) (Tropic.fork q3 1 (fun h => Input.B z) fun h =>
                                                              Tropic.Step.one q3) }) 1 (Input.B z) 7 rfl rfl
                                                            have q13 := fun (q1 : ¬0 ≤ Input.B z) => have q9 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) true _ _ q8 (Tropic.Step.sign_cover q3 (Input.B z) q1) :);
                                                              have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q7 :);
                                                              have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                              (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q10 :);
                                                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q11 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                            exact byContradiction q13))).reads.sub ((f.good h _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                     let q5 := Tropic.Step.one q4
                                                                                                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                                     have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                                                                                     let q10 := Tropic.Op.sub q4 q5 (Input.B z)
                                                                                                                     let q11 := Tropic.Op.sub q4 (Input.J z) (Input.l z)
                                                                                                                     let q12 := Tropic.Op.sub q4 (Input.l z) (Input.L z)
                                                                                                                     let q13 := Tropic.Op.sub q4 (Input.B z) (Input.l z)
                                                                                                                     let q14 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.B z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => q10)) (Tropic.fork q4 5
                                                                                                                       (Tropic.fork q4 4 (fun h => q11) fun h => Input.l z) (Tropic.fork q4 6 (fun h => Input.J z) (Tropic.fork q4 7 (fun h =>
                                                                                                                       q12) fun h => q13))) }
                                                                                                                     have q15 := Tropic.spot_intro q4 q14 5 (Input.l z) 15 rfl rfl
                                                                                                                     have q16 := Tropic.spot_intro q4 q14 6 (Input.J z) 15 rfl rfl
                                                                                                                     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) _ _ q15 _ _ q16 (Tropic.Op.subRow q4
                                                                                                                       (Input.J z) (Input.l z))
                                                                                                                     have q18 := Tropic.spot_intro q4 q14 2 (Input.L z) 15 rfl rfl
                                                                                                                     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) _ _ q18 _ _ q15 (Tropic.Op.subRow q4
                                                                                                                       (Input.l z) (Input.L z))
                                                                                                                     have q20 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                                                                                                     have q21 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                                                                                     have q22 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Input.J z) (Input.l z)) q21
                                                                                                                     have q23 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) q22
                                                                                                                     have q24 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q23
                                                                                                                     have q25 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                                                                                                                     have q26 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                                                                                                                     have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                     let q31 := Tropic.Step.two q4
                                                                                                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 (Input.J z) q5) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _
                                                                                                                       (@Input.j_size z))
                                                                                                                     have q33 := fun (q28 : Tropic.Good q4 true true (Input.J z)) => have q29 := (Tropic.Step.sign_zero q4 (Input.J z)
                                                                                                                       (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q28 :); (Tropic.Step.cmp_z _ _ _ _ q32 q29 :)
                                                                                                                     have q35 := fun (q9 : ¬Tropic.Promo q4 true (Input.J z) (Input.L z)) => have q27 := (Tropic.Lin.plus _ _ _ _
                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q9) (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 7))) q26 :);
                                                                                                                       (Tropic.Lin.finish q4 q14 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 15 6))
                                                                                                                          (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                                                                                                          (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0
                                                                                                                          (@Tropic.checked q4 q14 _ 15 rfl rfl) q33 :)
                                                                                                                     have q36 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q35)
                                                                                                                     have q37 := Tropic.Step.cmp_link _ q31 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q32)
                                                                                                                     have q38 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (And.right q8) q37
                                                                                                                       (Tropic.Mag.rootMark q4 (Scale.v z.G))
                                                                                                                     have q39 := Tropic.spot_intro q4 q14 1 (Input.B z) 15 rfl rfl
                                                                                                                     have q41 := Tropic.Lin.ofZero _ _ false (Input.B z) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q10 _
                                                                                                                       (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl)
                                                                                                                       (@Tropic.Op.subRow q4 q5 _)))
                                                                                                                     have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 _ _
                                                                                                                       (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 (Input.B z))
                                                                                                                     have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _
                                                                                                                       (@Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) _ _ q15 _ _ q39 (@Tropic.Op.subRow q4 _ _)) _ q19)
                                                                                                                     have q57 := fun (q55 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q55)
                                                                                                                     have q58 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (byContradiction q57)
                                                                                                                     have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q54) (Tropic.Pack.spot (Nat.pow 15 0)) q58
                                                                                                                     have q60 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                                                                                                     have q61 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q60
                                                                                                                     have q62 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) q61
                                                                                                                     have q63 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                                                                                                                     have q75 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                       (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                                                                                     have q77 := fun (q1 : ¬Scale.Mod z.G (Input.B z)) => have q44 := (fun (q42 : Tropic.Cmp q4 q31 (Input.B z) q5) =>
                                                                                                                       Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q14 _ _ q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _
                                                                                                                       (@Tropic.Mag.weak q4 q14 _ q31 _ _ q39 q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q42
                                                                                                                       (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q14 _ 15 rfl rfl)) :);
                                                                                                                       have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q44 :);
                                                                                                                       have q48 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.B z) q5 q1 :); have q50 := (fun (q40 : ¬Tropic.Cmp q4 q31
                                                                                                                       (Input.B z) q10) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                                       (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) q40 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 0))) q45 (Tropic.Pack.spot (Nat.pow 15 3)) q46 :); (Tropic.Lin.finish q4 q14 false
                                                                                                                       (Input.B z) true (Tropic.Pack.spot (Nat.pow 15 1)) q39 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0
                                                                                                                       (@Tropic.checked q4 q14 _ 15 rfl rfl) q48 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _
                                                                                                                       (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) (byContradiction q50) q48 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                                                                                                                       have q69 := (fun (q66 : Tropic.Good q4 true false q10) => have q67 := (Tropic.Step.sign_zero _ _ q66 (@Iff.mp _ _
                                                                                                                       (@Tropic.Op.leSub q4 q5 _) (@And.left _ _ (@Input.d_size z))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                                                       (byContradiction q50) q48 q67 :) :); have q71 := (fun (q52 : ¬Tropic.Cmp q4 q31 q10 (Input.L z)) =>
                                                                                                                       have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q63 :);
                                                                                                                       have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q62 _ q64 :);
                                                                                                                       (Tropic.Lin.finish q4 q14 true q10 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl)
                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                       (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot
                                                                                                                       (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                       (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                       (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0
                                                                                                                       (@Tropic.checked q4 q14 _ 15 rfl rfl) q69 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q48 :);
                                                                                                                       have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q18 (byContradiction q71) q72
                                                                                                                       (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q74 := (Tropic.Mag.plus _ _ _ _ q38 _
                                                                                                                       (Tropic.Mag.plus _ _ _ _ q51 _ q73) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                       (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
                                                                                                                     exact byContradiction q77))).reads _)

theorem legal_gap (h : x.Ready) : Legal x.gap := by
  suffices p4h : ∀ (I : Probe) (x_1 : NSA.Obj.El ↑I → NSA.Obj.El (Input.loc z)), Plot x_1 → Plot fun i => gap x (x_1 i) from fun I => plot_fun fun J r x a => p4h J x ‹Plot x›
  refine fun P i hi => (?_ : Plot fun i_1 => gap x (i i_1))
  exact plot_reads (r := fun p => x.gapRead (i p)) (by exact Plot.app (legal_ieval_const (gapRead x) P) hi) fun p => x.gap_reads h _

set_option maxHeartbeats 4000000 in
theorem rebate_reads (h : x.Ready) :
    Reads z Oracle.master x.rebate (reval (cloud z) x.gap) := by
  have e : x.rebate = Oracle.blend (cloud z) x.gapRead := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) (Shape.prod capture_1 capture_2)), Eq (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.rebate (capture.reader.table
       (E := capture.extra) (book := capture.book) w) capture.s.B x) fun (w : Oracle.World) => (rain capture).eval fun (i : capture.K.V) =>
       (fun (i : capture.K.V) => HSub.hSub (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) none (Tape.tap
          (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) capture.s.B (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
          (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) =>
                                           Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) })
          (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2)
                       (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra)
          (book := capture.book) w) (some i) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) capture.s.B (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
       (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) =>
                                        Shape.Label capture_2) (liftHom (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) })
       (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label (Shape.prod capture_1 capture_2) →+ Shape.Label capture_2) (β := fun (x : Shape.Label (Shape.prod capture_1 capture_2)) => Shape.Label capture_2) (liftHom
       (LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig)) }))) i w from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Input.shapes z
        let q15 : (Input.Reg z) := prod a b
        have q26 := @Oracle.blend._proof_1 (Input.loc z) (cloud z) (gapRead x)
        let q37 := stage x
        let q38 := scan x (snd a b)
        let q39 := Scan.tap q38 (cold z) (Input.B z)
        let q40 := Reel.reader q39
        have q57 := @Scan.tap._proof_1 z q37 q38 (cold z) (Input.B z)
        have q81 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q40
        have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q93 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q91 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
          (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.pairShape._proof_1 z a.val b.val) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q14 :); have q17 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q90 := (fun (q18 : Reidx q8.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C) (Shape.prod (q5 (q8.run (q18.run i)))
          (q9 (q18.run i)))) (q20 : Rep q18.stage x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q8) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run i))) q21 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run i)) q22 (Rep.reidx q10 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C)
          (Shape.prod ρ.1.2 ρ.2)) (batches q15) _ x _ q19 q23 q20 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@rebate._proof_1 z a b x) _ q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (cloud._proof_1 z) _ q21 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run (q8.run (q18.run i)))).K.V) (@Transfer.Prog.models_empty q18.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q29 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (Input.loc z)) (cloud z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q8.run (q18.run i)))).K.V⟩) (fun i => rain (q2 (q4.run (q8.run (q18.run i))))) q28 q27 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Oracle.World) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q30 (@Transfer.tr_std q18.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :);
          have q82 : (∀ (q33 : NSA.Obj.El (Input.loc z)) (q34 : Reidx q18.stage) (q35 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run (q18.run (q34.run i))))).K.V), Rep q34.stage (α := fun (i : ShelfModel.Sample) => (q2 (q4.run (q8.run
            (q18.run (q34.run i))))).K.V) q33 q35 → Rep q34.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)) => ρ.fst (β := fun
            (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ).snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i)))
            (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) none (Tape.tap (α := Catalog.Sym
            (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
            (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                             (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                             (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
            (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                             (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                             (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
            (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table
            (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) (some (q35 i)) (Tape.tap (α := Catalog.Sym
            (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
            (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                             (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                             (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
            (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                             (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                             (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
            (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }))).1.1.2 → ℝ) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) =>
            ρ.1.1.2 → ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) => HSub.hSub (α := ρ.1.1.2 → ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun
            (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) => ρ.1.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ))
            (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q40) (Reel.reader (v := hot z q33) (Scan.tap q38 (hot z q33) (Input.B z)))) (NSA.Arr Oracle.Worlds
            (fixed ℝ)) (q81 (Reel.reader (v := hot z q33) (Scan.tap q38 (hot z q33) (Input.B z))))) fun (i : ShelfModel.Sample) => HSub.hSub (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) =>
            Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ).snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun
            (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C))
            (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) none
            (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym
            (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
            (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                               (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                               (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))))
                               (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2
            (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run
                                                                                                      (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) =>
                                                                                                      Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
            (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
            (q34.run i)))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) (some (q35 i)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
            (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                               (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                               (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))))
                               (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2
            (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run
                                                                                                      (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) =>
                                                                                                      Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
            (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
            (q34.run i)))))) }))).1.1.2 → ℝ) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) =>
            Type) → ℝ).snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun
            (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra)
            (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx
            (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
            (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                               (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                               (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))))
                               (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2
            (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run
                                                                                                      (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) =>
                                                                                                      Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
            (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
            (q34.run i)))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) (some (q35 i)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
            (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                               (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                               (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))))
                               (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2
            (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run
                                                                                                      (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) =>
                                                                                                      Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
            (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
            (q34.run i)))))) }))).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ)) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) =>
            Type) → ℝ).snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.snd (β := fun (x : PUnit.{1}) => Type) → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun
            (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra)
            (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx
            (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
            (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                               (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                               (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))))
                               (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2
            (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run
                                                                                                      (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) =>
                                                                                                      Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
            (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
            (q34.run i)))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) (some (q35 i)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run
            (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
            (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                               (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                               (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))))
                               (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2
            (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run
                                                                                                      (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label
                                                                                                      (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) =>
                                                                                                      Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run
            (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
            (q34.run i)))))) }))).2) := (fun (q33 : NSA.Obj.El (Input.loc z)) (q34 : Reidx q18.stage) (q35 : (i : ShelfModel.Sample) → (q2 (q4.run (q8.run (q18.run (q34.run i))))).K.V) (q36 : Rep q34.stage q33 q35) =>
          let q41 := (Scan.tap q38 (hot z q33) (Input.B z) :); let q42 := (Reel.reader q41 :); have q43 := (@instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q40 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type Oracle.World) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q8) q18) q34 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q18.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q45 :);
          have q47 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q18) q34 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q18.run
          (q34.run i)))) q46 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run (q34.run i))) q48 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q34) :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q15.val _ (fun i => Shape.prod (q5 (q8.run (q18.run
          (q34.run i)))) (q9 (q18.run (q34.run i)))) q46 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q15) _ x _ (fun i => q19 (q34.run i)) q51 (@Rep.reidx _ _ _ x q19 q20 q34) :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q15 x) _ q52 :); have q54 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩) (fun i => Bundle.ctx (q19 (q34.run i))) q46 q53 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q46 :); have q56 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
          (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) (cold z) (fun i =>
          ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩, Bundle.ctx (q19 (q34.run i))⟩) (fun i => none) q54 q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.B._proof_1 z) _ q46 :);
          have q59 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i =>
          ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩) (fun i => none) q46 q55 :); have q60 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q37
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩, none⟩) (fun i => Bundle.ctx (q19 (q34.run i))) q59 q53 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.B z) _ (fun i => (q2 (q4.run
          (q8.run (q18.run (q34.run i))))).s.B) q60 q58 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _
          (@Transfer.Prog.models_push _ _ _ q7 _ a.val _ _ q46 q47) (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q34)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q18.run
          (q34.run i))) q52 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q18) q34) :); have q64 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z q15 b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ =>
          Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q15.val) x) b.val) (snd a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩, Shape.prod (q5 (q8.run (q18.run
          (q34.run i)))) (q9 (q18.run (q34.run i)))⟩, q19 (q34.run i)⟩, q9 (q18.run (q34.run i))⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i)))).Sig (q9 (q18.run
          (q34.run i))).Sig) q63 q62 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q15 x b (snd a b)) _ q64 :); have q66 := (@Transfer.Prog.models_push q34.stage
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q37) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q37) (Input.B z)) q38 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
          (q18.run (q34.run i))))⟩, none⟩, Bundle.ctx (q19 (q34.run i))⟩, (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B⟩) (fun i => { Dest := Shape.Label (q9 (q18.run (q34.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2
          (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i)))).Sig (q9 (q18.run (q34.run i))).Sig)) }) q61 q65 :); have q67 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q37) (cold z)) q39 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩, Bundle.ctx (q19 (q34.run i))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9
          (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                    (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
                                                    (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label
                                                    (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) })) q56
          (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q66) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37 (cold z) q39) _ q67 :); have q69 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type)
          (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q40 (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun (i : ShelfModel.Sample)
          (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra)
          (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
          (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
          (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9
          (q18.run (q34.run i)))))) }))) q44 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ q33 _ q35 q46 q36 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z q33) _ q70 :);
          have q72 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) (hot z q33) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run
          (q34.run i))))⟩, Bundle.ctx (q19 (q34.run i))⟩) (fun i => some (q35 i)) q54 q71 :); have q73 := (@Scan.tap._proof_1 z q37 q38 (hot z q33) (Input.B z) :); have q74 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (hot z q33) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩) (fun i => some
          (q35 i)) q46 q71 :); have q75 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (hot z q33)) q37 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run
          (q34.run i))))⟩, some (q35 i)⟩) (fun i => Bundle.ctx (q19 (q34.run i))) q74 q53 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.B z) _ (fun i => (q2 (q4.run (q8.run (q18.run
          (q34.run i))))).s.B) q75 q58 :); have q77 := (@Transfer.Prog.models_push q34.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q37)
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (hot z q33)) q37) (Input.B z)) q38 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q18.run (q34.run i))))⟩, some (q35 i)⟩, Bundle.ctx (q19 (q34.run i))⟩, (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B⟩) (fun i =>
          { Dest := Shape.Label (q9 (q18.run (q34.run i))), fn := DFunLike.coe (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i)))).Sig (q9 (q18.run
          (q34.run i))).Sig)) }) q76 q65 :); have q78 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
          (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q37 (hot z q33)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q37) (hot z q33)) q41 (fun i => ⟨⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q18.run (q34.run i))))⟩, Bundle.ctx (q19 (q34.run i))⟩, some (q35 i)⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
          (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
          (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9
          (q18.run (q34.run i)))))) })) q72 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q77) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37 (hot z q33) q41) _ q78 :);
          have q80 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ)
          (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q40) q42 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C))
          (c := Bundle.ctx (q19 (q34.run i))) (Reader.table (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) none
          (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19
          (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5
                             (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run
                             (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom
          (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run
          (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9
          (q18.run (q34.run i)))))) }))) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (c := Bundle.ctx (q19 (q34.run i))) (Reader.table
          (E := (q2 (q4.run (q8.run (q18.run (q34.run i))))).extra) (book := (q2 (q4.run (q8.run (q18.run (q34.run i))))).book) (q2 (q4.run (q8.run (q18.run (q34.run i))))).reader w) (some (q35 i)) (Tape.tap (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i))) (q2 (q4.run (q8.run (q18.run (q34.run i))))).s.B (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run (q34.run i))))).C)) (Bundle.ctx (q19 (q34.run i)))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run
                                                                           (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                                           (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run
                                                                           (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd
          (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9
          (q18.run (q34.run i)))))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run
                                                    (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i)))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run
                                                    (q34.run i)))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.prod (q5 (q8.run (q18.run (q34.run i)))) (q9 (q18.run (q34.run i))))) => Shape.Label
                                                    (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (Shape.Sig (g := (q2
          (q4.run (q8.run (q18.run (q34.run i))))).g) (q5 (q8.run (q18.run (q34.run i))))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run (q34.run i))))).g) (q9 (q18.run (q34.run i)))))) }))) q69 q79 :);
          (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q80 :) :); have q83 := (opack_rep (Input.loc z) Oracle.Read (fun i => q40 - Reel.reader (Scan.tap q38 (hot z i) (Input.B z))) _ _ (fun (i : ShelfModel.Sample) (i_1 : (q2 (q4.run (q8.run
          (q18.run i)))).K.V) => HSub.hSub (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run (q18.run i)))).extra)
          (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Bundle.ctx (q19 i)) (q2 (q4.run (q8.run
          (q18.run i)))).s.B (X := Shot.Dest (X := (Bundle.ctx (q19 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run
          (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                       (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                       (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g)
          (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table
          (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) (some i_1) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C)) (Bundle.ctx (q19 i)) (q2 (q4.run (q8.run (q18.run i)))).s.B (X := Shot.Dest (X := (Bundle.ctx (q19 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run
                                  (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) : Shot ((Bundle.ctx (q19 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run
                                              (q18.run i))) (q9 (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod
                                              (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g)
                                              (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) : Shot ((Bundle.ctx (q19 i)).Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C))) }))) (@Transfer.Prog.rep_readType _ _ _ _ _ q21) q32 q82 :); have q84 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2)
          (fun ρ => ρ.1.2 → Oracle.World → ℝ) (NSA.Arr (Input.loc z) Oracle.Read) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty (Input.loc z)) (cloud z)) (gapRead x) (fun i => ⟨⟨PUnit.unit, (q2 (q4.run (q8.run (q18.run i)))).K.V⟩, rain (q2 (q4.run (q8.run (q18.run i))))⟩) (fun (i : ShelfModel.Sample) (i_1 : (q2
          (q4.run (q8.run (q18.run i)))).K.V) => HSub.hSub (α := Oracle.World → ℝ) (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table (E := (q2 (q4.run (q8.run
          (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) none (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Bundle.ctx (q19 i)) (q2
          (q4.run (q8.run (q18.run i)))).s.B (X := Shot.Dest (X := (Bundle.ctx (q19 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run
          (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) })
          (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                       (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                       (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g)
          (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) }))) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C)) (Reader.table
          (E := (q2 (q4.run (q8.run (q18.run i)))).extra) (book := (q2 (q4.run (q8.run (q18.run i)))).book) (q2 (q4.run (q8.run (q18.run i)))).reader w) (some i_1) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C)) (Bundle.ctx (q19 i)) (q2 (q4.run (q8.run (q18.run i)))).s.B (X := Shot.Dest (X := (Bundle.ctx (q19 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run (q18.run i))) (q9
                                  (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q8.run
                                  (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) : Shot ((Bundle.ctx (q19 i)).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run
          (q18.run i)))).C))) }) (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod (q5 (q8.run
                                              (q18.run i))) (q9 (q18.run i))) →+ Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (Shape.prod
                                              (q5 (q8.run (q18.run i))) (q9 (q18.run i)))) => Shape.Label (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))) (liftHom (LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q18.run i)))).g)
                                              (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q5 (q8.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q8.run (q18.run i)))).g) (q9 (q18.run i))))) : Shot ((Bundle.ctx (q19 i)).Ω
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q18.run i)))).C))) }))) q29 q83 :); have q85 := (Transfer.tr_eq _ _ (rebate x) (Oracle.blend (cloud z) (gapRead x)) _ _ q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q84) :);
          have q88 := (fun (q86 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run (q18.run q86)))) (q5 (q8.run (q18.run q86))) (q9 (q18.run q86)) (q19 q86) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q85 q88) :) :);
          (Transfer.discharge _ _ (batches q15) _ _ q17 q90 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q91 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q93 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q95 :)
        exact Transfer.doneClose _ _ q97); clear x rebate_reads h; intro capture capture capture x); funext w
    rw [eval_rain]; rfl
  rw [e]; exact reads_blend _ _ (x.gap_reads h)

theorem gap_nn (h : x.Ready) (i : z.loc) : 0 ≤ x.gap i :=
  sub_nonneg.mpr (Scan.cool _ _ h _ (by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.one q4
                                         have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                         have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                         let q10 := Tropic.Op.sub q4 q5 (Input.B z)
                                         let q11 := Tropic.Op.sub q4 (Input.J z) (Input.l z)
                                         let q12 := Tropic.Op.sub q4 (Input.l z) (Input.L z)
                                         let q13 := Tropic.Op.sub q4 (Input.B z) (Input.l z)
                                         let q14 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.B z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => q10))
                                                                            (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => Input.l z) (Tropic.fork q4 6 (fun h => Input.J z) (Tropic.fork q4 7 (fun h => q12) fun h => q13))) }
                                         have q15 := Tropic.spot_intro q4 q14 5 (Input.l z) 15 rfl rfl
                                         have q16 := Tropic.spot_intro q4 q14 6 (Input.J z) 15 rfl rfl
                                         have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) _ _ q15 _ _ q16 (Tropic.Op.subRow q4 (Input.J z) (Input.l z))
                                         have q18 := Tropic.spot_intro q4 q14 2 (Input.L z) 15 rfl rfl
                                         have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) _ _ q18 _ _ q15 (Tropic.Op.subRow q4 (Input.l z) (Input.L z))
                                         have q20 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                         have q21 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                         have q22 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Input.J z) (Input.l z)) q21
                                         have q23 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) q22
                                         have q24 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q23
                                         have q25 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                                         have q26 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                                         have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q31 := Tropic.Step.two q4
                                         have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 (Input.J z) q5) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                         have q33 := fun (q28 : Tropic.Good q4 true true (Input.J z)) => have q29 := (Tropic.Step.sign_zero q4 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q28 :);
                                           (Tropic.Step.cmp_z _ _ _ _ q32 q29 :)
                                         have q35 := fun (q9 : ¬Tropic.Promo q4 true (Input.J z) (Input.L z)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q26 :);
                                           (Tropic.Lin.finish q4 q14 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q33 :)
                                         have q36 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q35)
                                         have q37 := Tropic.Step.cmp_link _ q31 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q32)
                                         have q38 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (And.right q8) q37 (Tropic.Mag.rootMark q4 (Scale.v z.G))
                                         have q39 := Tropic.spot_intro q4 q14 1 (Input.B z) 15 rfl rfl
                                         have q41 := Tropic.Lin.ofZero _ _ false (Input.B z) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q10 _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 q5 _
                                           (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (@Tropic.Op.subRow q4 q5 _)))
                                         have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 (Input.B z))
                                         have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) _ _ q15 _ _ q39 (@Tropic.Op.subRow q4 _ _)) _ q19)
                                         have q57 := fun (q55 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q55)
                                         have q58 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (byContradiction q57)
                                         have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q54) (Tropic.Pack.spot (Nat.pow 15 0)) q58
                                         have q60 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                         have q61 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q60
                                         have q62 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) q61
                                         have q63 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                                         have q75 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                         have q77 := fun (q1 : ¬Scale.Mod z.G (Input.B z)) => have q44 := (fun (q42 : Tropic.Cmp q4 q31 (Input.B z) q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q14 _ _ q5 _
                                           (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ (@Tropic.Mag.weak q4 q14 _ q31 _ _ q39 q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q42 (@Tropic.Step.cmp_z q4 _ _ q5 q1)
                                           (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q14 _ 15 rfl rfl)) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q44 :);
                                           have q48 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.B z) q5 q1 :); have q50 := (fun (q40 : ¬Tropic.Cmp q4 q31 (Input.B z) q10) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                           (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) q40 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q45 (Tropic.Pack.spot (Nat.pow 15 3)) q46 :);
                                           (Tropic.Lin.finish q4 q14 false (Input.B z) true (Tropic.Pack.spot (Nat.pow 15 1)) q39 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                           (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 3))))
                                           (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q48 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl)
                                           (byContradiction q50) q48 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q69 := (fun (q66 : Tropic.Good q4 true false q10) => have q67 := (Tropic.Step.sign_zero _ _ q66 (@Iff.mp _ _
                                           (@Tropic.Op.leSub q4 q5 _) (@And.left _ _ (@Input.d_size z))) :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q48 q67 :) :); have q71 := (fun (q52 : ¬Tropic.Cmp q4 q31 q10 (Input.L z)) =>
                                           have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q52) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 7))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q62 _ q64 :); (Tropic.Lin.finish q4 q14 true q10 false (Tropic.Pack.spot
                                           (Nat.pow 15 3)) (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                           (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot
                                           (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q69 :) :);
                                           have q72 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q48 :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q18 (byContradiction q71) q72
                                           (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q74 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q51 _ q73) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
                                         exact byContradiction q77)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                          have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z)) (Tropic.fork q3 1 (fun h =>
                                                                            Input.B z) fun h => Tropic.Step.one q3) }) 0 (Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z)) 7 rfl rfl
                                                                          have q5 := Tropic.Op.leSub q3 (Tropic.Step.one q3) (Input.B z)
                                                                          have q6 := @Iff.mp (1 ≤ Input.B z) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z))) q5 (@And.left _ _ (@Input.d_size z))
                                                                          have q7 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q3) _ _ _ q4 q6
                                                                          have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Input.B z)) (Tropic.fork q3 1 (fun h =>
                                                                            Input.B z) fun h => Tropic.Step.one q3) }) 1 (Input.B z) 7 rfl rfl
                                                                          have q13 := fun (q1 : ¬0 ≤ Input.B z) => have q9 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) true _ _ q8 (Tropic.Step.sign_cover q3 (Input.B z) q1) :);
                                                                            have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q7 :);
                                                                            have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                                            (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q10 :);
                                                                            (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q11 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                          exact byContradiction q13)))

/-- Pays for local projection loss, by monotonicity in depth. -/
theorem gap_ge (h : x.Ready) (i : z.loc) :
    z.G.res z.D * ((x.sale Oracle.master h).image (snd a b)).dim -
      ((x.pane Oracle.master (hot z i) h).image (snd a b)).dim ≤ x.gap i := by
  rw [← x.scan_eq,← (x.image_record _ _ h _).fare, span_hot]
  exact Scan.gap _ _ h _ (by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                              have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                              let q10 := Tropic.Op.sub q4 (Input.D z) (Input.B z)
                              let q11 := Tropic.Op.sub q4 (Input.B z) (Input.l z)
                              let q12 := Tropic.Op.sub q4 (Input.l z) (Input.L z)
                              let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => q10)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Input.B z) fun h => q11) (Tropic.fork q4 6 (fun h => Input.l z) fun h => q12)) }
                              have q14 := Tropic.spot_intro q4 q13 4 (Input.B z) 15 rfl rfl
                              have q15 := Tropic.spot_intro q4 q13 1 (Input.D z) 15 rfl rfl
                              have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) _ _ q14 _ _ q15 (Tropic.Op.subRow q4 (Input.D z) (Input.B z))
                              have q17 := Tropic.spot_intro q4 q13 6 (Input.l z) 15 rfl rfl
                              have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 5 q11 15 rfl rfl) _ _ q17 _ _ q14 (Tropic.Op.subRow q4 (Input.B z) (Input.l z))
                              have q19 := Tropic.spot_intro q4 q13 2 (Input.L z) 15 rfl rfl
                              have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 7 q12 15 rfl rfl) _ _ q19 _ _ q17 (Tropic.Op.subRow q4 (Input.l z) (Input.L z))
                              have q21 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                              have q22 := And.left (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                              have q23 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (Input.D z) (Input.B z)) q22
                              have q24 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) q23
                              have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Input.D z) _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q24
                              have q26 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                              have q27 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q26
                              have q28 := Tropic.Lin.ofGood q4 q13 true (Input.D z) true q11 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q13 5 q11 15 rfl rfl) q27
                              have q30 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                              have q31 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ (Tropic.spot_intro q4 q13 7 q12 15 rfl rfl) q30
                              have q45 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                              have q47 := fun (q1 : ¬Scale.Mod z.G (Input.D z)) => have q37 := (fun (q34 : Tropic.Good q4 true true (Input.D z)) => have q35 := (Tropic.Step.sign_zero q4 (Input.D z) (@And.left _ _ (@And.right _ _
                                (@Input.d_size z))) q34 :); (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.D z) q5 q1 q35 :) :); have q39 := (fun (q9 : ¬Tropic.Promo q4 true (Input.D z) (Input.L z)) => have q29 := (Tropic.Lin.ofNotPromo q4 q13
                                (Input.D z) true (Input.L z) (Tropic.Pack.spot (Nat.pow 15 2)) q19 q9 :); have q32 := (Tropic.Lin.plus q4 q13 true (Input.D z) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q29 (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 15 7))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q28 _ q32 :); (Tropic.Lin.finish q4 q13 true (Input.D z) true
                                (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q33) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q37 :) :);
                                have q40 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q39) :); have q41 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.D z) q5 q1 :); have q42 := (Tropic.Step.cmp_link _
                                (Tropic.Step.two q4) _ _ q40 q41 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) (And.right q8) q42 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :);
                                have q44 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q15 _ _ q19 q40 q41 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) _ _ q15 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
                              exact byContradiction q47)) (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               let q5 := Tropic.Step.one q4
                                                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                               have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                               let q10 := Tropic.Op.sub q4 q5 (Input.B z)
                                                               let q11 := Tropic.Op.sub q4 (Input.J z) (Input.l z)
                                                               let q12 := Tropic.Op.sub q4 (Input.l z) (Input.L z)
                                                               let q13 := Tropic.Op.sub q4 (Input.B z) (Input.l z)
                                                               let q14 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.B z) (Tropic.fork q4 2 (fun h => Input.L z)
                                                                                                  fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => Input.l z) (Tropic.fork q4 6 (fun h => Input.J z) (Tropic.fork q4 7
                                                                 (fun h => q12) fun h => q13))) }
                                                               have q15 := Tropic.spot_intro q4 q14 5 (Input.l z) 15 rfl rfl
                                                               have q16 := Tropic.spot_intro q4 q14 6 (Input.J z) 15 rfl rfl
                                                               have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) _ _ q15 _ _ q16 (Tropic.Op.subRow q4 (Input.J z) (Input.l z))
                                                               have q18 := Tropic.spot_intro q4 q14 2 (Input.L z) 15 rfl rfl
                                                               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) _ _ q18 _ _ q15 (Tropic.Op.subRow q4 (Input.l z) (Input.L z))
                                                               have q20 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                                               have q21 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                               have q22 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Input.J z) (Input.l z)) q21
                                                               have q23 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 4 q11 15 rfl rfl) q22
                                                               have q24 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q23
                                                               have q25 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                                                               have q26 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                                                               have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let q31 := Tropic.Step.two q4
                                                               have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 (Input.J z) q5) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                                               have q33 := fun (q28 : Tropic.Good q4 true true (Input.J z)) => have q29 := (Tropic.Step.sign_zero q4 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q28 :);
                                                                 (Tropic.Step.cmp_z _ _ _ _ q32 q29 :)
                                                               have q35 := fun (q9 : ¬Tropic.Promo q4 true (Input.J z) (Input.L z)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q26 :);
                                                                 (Tropic.Lin.finish q4 q14 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q33 :)
                                                               have q36 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q35)
                                                               have q37 := Tropic.Step.cmp_link _ q31 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q32)
                                                               have q38 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (And.right q8) q37 (Tropic.Mag.rootMark q4 (Scale.v z.G))
                                                               have q39 := Tropic.spot_intro q4 q14 1 (Input.B z) 15 rfl rfl
                                                               have q41 := Tropic.Lin.ofZero _ _ false (Input.B z) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q10 _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 q5 _
                                                                 (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (@Tropic.Op.subRow q4 q5 _)))
                                                               have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 (Input.B z))
                                                               have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) _ _ q15 _ _ q39
                                                                 (@Tropic.Op.subRow q4 _ _)) _ q19)
                                                               have q57 := fun (q55 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q55)
                                                               have q58 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) (byContradiction q57)
                                                               have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q54) (Tropic.Pack.spot (Nat.pow 15 0)) q58
                                                               have q60 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                                                               have q61 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q60
                                                               have q62 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 8 q13 15 rfl rfl) q61
                                                               have q63 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 7 q12 15 rfl rfl) q25
                                                               have q75 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                               have q77 := fun (q1 : ¬Scale.Mod z.G (Input.B z)) => have q44 := (fun (q42 : Tropic.Cmp q4 q31 (Input.B z) q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q14 _ _ q5 _
                                                                 (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ (@Tropic.Mag.weak q4 q14 _ q31 _ _ q39 q5 _ (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q42
                                                                 (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q14 _ 15 rfl rfl)) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                 (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) q44 :); have q48 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.B z) q5 q1 :); have q50 := (fun (q40 : ¬Tropic.Cmp q4 q31
                                                                 (Input.B z) q10) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) q40 :); have q47 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q45 (Tropic.Pack.spot (Nat.pow 15 3)) q46 :); (Tropic.Lin.finish q4 q14 false (Input.B z) true (Tropic.Pack.spot
                                                                 (Nat.pow 15 1)) q39 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 3))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q48 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _
                                                                 (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) (byContradiction q50) q48 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q69 := (fun (q66 : Tropic.Good q4 true false q10) =>
                                                                 have q67 := (Tropic.Step.sign_zero _ _ q66 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q5 _) (@And.left _ _ (@Input.d_size z))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                 (byContradiction q50) q48 q67 :) :); have q71 := (fun (q52 : ¬Tropic.Cmp q4 q31 q10 (Input.L z)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q62 _ q64 :); (Tropic.Lin.finish q4 q14 true q10 false (Tropic.Pack.spot (Nat.pow 15 3))
                                                                 (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                 (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                                                 (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0 (@Tropic.checked q4 q14 _ 15 rfl rfl) q69 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q48 :);
                                                                 have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 15 rfl rfl) _ _ q18 (byContradiction q71) q72 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                                                                 have q74 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q51 _ q73) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q4 q14 0 q5 15 rfl rfl) _ _ q39 q1 q7 _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
                                                               exact byContradiction q77)) z.d_size.2.2.1

variable (y : Batch a) (f : z.sig.Arr a b)

theorem gap_chart (h : y.Ready) (i : z.loc) :
    z.G.res z.D * ((y.zone h).image f).dim -
      ((y.pane Oracle.master (hot z i) h).image f).dim ≤ (y.chart f).gap i := by
  have k := gap_ge _ (h.chart f) i
  rw [y.sale_chart f Oracle.master h,y.pane_chart f _ _ h, ← Zone.image_comp,
    ← Zone.image_comp, show (snd a b).comp ((Knobs.id _).pair f) = f from by
      (suffices q0 : ∀ (capture : Frame), ∀ (x10 : Shape capture.g), ∀ (x11 : Shape capture.g), ∀ (x12 : Shape.Hom x10 x11), @Eq (Shape.Hom x10 x11) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) x10.Sig
         ((Shape.prod x10 x11).Sig) x11.Sig _ _ _ _ ((Shape.prod x10 x11).add.toAddCommMonoid) _ x10.mod ((Shape.prod x10 x11).mod) x11.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g))
         (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x10⟩, Shape.prod x10 x11⟩, x11⟩, LinearMap.snd (Grid.𝕜 capture.g) x10.Sig x11.Sig⟩, LinearMap.prod LinearMap.id x12⟩) (LinearMap.snd (Grid.𝕜 capture.g) x10.Sig x11.Sig)
         (LinearMap.prod LinearMap.id x12)) x12 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := Input.shapes z
          have q18 := @Input.knobs._proof_3 z a (prod a b) b (snd a b) (Arr.pair (Knobs.id a) f)
          let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
          let q28 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 q27
            (prod a b).val) b.val
          have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage a.val q5) => have q44 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
            (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Shape.Hom ρ.1.2 ρ.2) _ _ q13 :); have q42 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : Rep q15.stage f q16) =>
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :);
            have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q19 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :); have q21 := (Transfer.Prog.models_push _
            (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run i)) q20 (Rep.reidx q10 q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q21 :);
            have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q19 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :); have q24 := (Transfer.Prog.models_push _
            (fun ρ => Shape ρ.1.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run (q15.run i))) (q9 (q15.run i))) q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9
            (q15.run i)) q24 (Rep.reidx q10 q15) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _ q23 (Rep.reidx q10 q15)) :);
            have q29 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (prod a b) b) q28 (snd a b) (fun i =>
            ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run i)))⟩, q5 (q8.run (q15.run i))⟩, Shape.prod (q5 (q8.run (q15.run i))) (q9 (q15.run i))⟩, q9 (q15.run i)⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q15.run i)))).g) (q5
            (q8.run (q15.run i))).Sig (q9 (q15.run i)).Sig) q25 q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q23 (@Rep.reidx _ q7 _ a.val _
            (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run i)) q30 (Rep.reidx q10 q15) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
            (Input.knobs._proof_1 z a) _ q23 :); have q33 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2)
            (Input.Map z a a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
            Shape ρ.1.2.g) q7 q27 a.val) b.val) (Knobs.id a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run i)))⟩, q5 (q8.run (q15.run i))⟩, q5 (q8.run (q15.run i))⟩, q9 (q15.run i)⟩) (fun i => LinearMap.id) q31 q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ q16 q33 q17 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_5 z a b a (Knobs.id a) f) _ q34 :);
            have q36 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a
            (prod a b)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (prod a b) b) q28 (snd a b)) (Arr.pair (Knobs.id a) f)
            (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run i)))⟩, q5 (q8.run (q15.run i))⟩, Shape.prod (q5 (q8.run (q15.run i))) (q9 (q15.run i))⟩, q9 (q15.run i)⟩, LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q15.run i)))).g) (q5
            (q8.run (q15.run i))).Sig (q9 (q15.run i)).Sig⟩) (fun i => LinearMap.prod LinearMap.id (q16 i)) q29 q35 :); have q37 := (Transfer.tr_eq _ _ (Arr.comp (snd a b) (Arr.pair (Knobs.id a) f)) _ _ _
            (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q36) q17 :); have q40 := (fun (q38 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run (q15.run q38)))) (q5 (q8.run (q15.run q38))) (q9 (q15.run q38)) (q16 q38) :);
            (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q37 q40) :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q14 q42 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q44 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
            (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q48 :)
          exact Transfer.doneClose _ _ q50); clear f gap_chart k; intro capture capture capture f); rfl] at k
  exact k

/-- Thus graph rebate pays for selected losses (groups disjoint). -/
theorem gap_sum (h : y.Ready) :
    Scale.sumOn z.marks (fun p =>
      z.G.res z.D * ((y.zone h).image f).dim - ((red p (y.zone h)).image f).dim) ≤
    reval (cloud z) (y.chart f).gap := by
  let c := z.G.res z.D * ((y.zone h).image f).dim
  let l := fun p i => (if Inside p i then c else 0) -
    Lab.length Oracle.master (hot z i) ((y.pan p h).map f)
  have hl : Legal l := by exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Scale.legal_sub J_1) (plot_ite (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) × ρ.1.2.K.V)
                            (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) (fun ρ => ρ.1.2.K.V) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                            ρ.2.Label) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                            (plot_id J_1)))) ‹Plot x_1›)) (legal_auto c J_1) (legal_auto 0 J_1))) (Plot.app (Plot.app (Plot.app (Lab.legal_length Oracle.master J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V)
    (fun ρ => Option ρ.1.2.K.V) (fun ρ => some ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) ‹Plot x_1›)))
    (legal_auto b J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plan.legal_map J_1) (legal_auto a J_1)) (legal_auto b J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pan J_1) (legal_auto a J_1)) (legal_auto y J_1)) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => h))) (legal_auto f J_1)))
  apply le_trans _ (combine hl (legal_gap _ (h.chart f)) (gap_nn _ (h.chart f)) _ _)
  · refine Scale.sumOn_mono _ (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (Scale.res z.G (Input.D z) * Zone.dim (Zone.image (zone y h) f)) J)) (Plot.app (Plot.app (Zone.legal_dim J)
      (legal_auto b J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto a J)) (legal_auto b J)) (Plot.app (Plot.app (Plot.app (legal_red J) ‹Plot x›) (legal_auto a J)) (legal_auto (zone y h) J))) (legal_auto f J))))
      (by exact fun I => plot_fun fun J r x a => plot_reval (legal_auto (Input.loc z) J) (legal_auto (cloud z) J) (Plot.app (hl J) ‹Plot x›)) fun p hp => ?_
    unfold l
    rw [red_eq, ← Lab.zone_map, ambient_dim,
      reval_sub _ (by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) × ρ.1.2.K.V) (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2)
                        (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) (fun ρ => ρ.1.2.K.V) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) (Input.P z)
                        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) p) J) ‹Plot x›)) (legal_auto c J) (legal_auto 0 J))
        (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Lab.legal_length Oracle.master J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Option ρ.1.2.K.V) (fun ρ => some ρ.2)
              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) ‹Plot x›))) (legal_auto b J)) (legal_auto (Plan.map
        (pan y p h) f) J)), ingress hp]
  · intro p i e
    simp [l,Lab.length,e]
  · intro p i e
    unfold l
    change _ - ((localAt i).zone _).dim ≤ _
    rw [if_pos e, Lab.zone_map, pan_local, if_pos e]
    exact gap_chart ..

end Batch

/-- Height inequality by graph split. -/
theorem ht_grade (U : (C z).Zone a) (f : z.sig.Arr a b) :
    ht (U.ker f) + ht (U.image f) +
        Scale.sumOn z.marks (fun p =>
          z.G.res z.D * (U.image f).dim - ((red p U).image f).dim) ≤
      (1 + disc z) * ht U := by
  obtain ⟨y,h,rfl⟩ := rep U
  exact (add_le_add le_rfl (y.gap_sum f h)).trans
    (Batch.chart_bonus h f (Batch.rebate_reads _ (h.chart f)))

abbrev gauge (z : Input) :
    QGauge z.G z.P z.marks (z.G.res z.D) z.sig where
  C := C z
  H := H z
  red := red
  legal_red := legal_red
  depth_nonneg := D_nonneg z
  free_red hp := free_red hp
  red_off hp := red_off hp
  red_carries p := red_carries p
  δ := disc z
  δ_nonneg := disc_nonneg
  lip := lip z
  lip_nonneg := lip_nonneg
  ht := ht
  ht_isWeight := ht_weight
  ht_change := ht_change
  ht_grade := ht_grade
