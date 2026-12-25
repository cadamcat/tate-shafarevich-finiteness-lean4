-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Spark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

namespace Kiln
variable {F : Frame} {a : Shape F.g} (x : Bundle F.C.tokens a)

@[implicit_reducible] def glass (v : V F) (t : Test (F.K.ports v) a.Label) :
    Mold F v a :=
  ⟨⟨x.ctx,0,t⟩,id⟩

variable (r : Voice a)

@[implicit_reducible] def slot : (letters F).Key :=
  let h : (letters F).Fund := .inl 0
  ⟨⟨_,x,r⟩,0,⟨⟨0,0,0,h⟩,h⟩⟩

def rod : (letters F).Expr (port F a) :=
  DFinsupp.single (slot x r) (.id, r.cast)

def cord : (letters F).Expr ⟨a,r⟩ :=
  DFinsupp.single (slot x r) (.id, .id _)

def line (t : F.Cmd r) (d : ℝ) : (letters F).Guard :=
  {⟨⟨a,r⟩,t,d,cord x r⟩}

variable (v : V F)

@[simp] theorem render_rod (u) :
    printOut F v ((spark v (slot x r)).render (rod x r) (r.code u)) = u := by
  rw [rod,Assign.render_single,spark_self,AddMonoidHom.comp_id,amp_apply]
  change printOut F (a:=a) v (liftHom LinearMap.id (r.cast _), r.cast _) = _
  rw [Voice.cast_code]
  cases v <;> rfl

def hear (g : (letters F).Guard) : Test (F.K.ports v) a.Label :=
  ((spark v (slot x r)).panel v g).pull r.code

@[simp] theorem hear_empty : hear x r v ∅ = 0 := by simp [hear]

theorem hear_union (g h) :
    Ties (hear x r v (g ∪ h)) (hear x r v g + hear x r v h) := by
  unfold hear; rw [← Test.add_pull]
  exact (Assign.panel_union _ _ _ _).pull _

@[simp] theorem hear_eye (d) :
    hear x r v {⟨_,eye F a,d,rod x r⟩} =
      Test.exact (hurdle F v + δ v d) id := by
  have e := ping_shift (eye F a) v 0 d
  rw [zero_add,ping_eye,Test.exact_shift] at e
  simp [hear,Assign.probe,e,Function.comp_def]; rfl

def melted (t : F.Cmd r) (u : F.K.V) (d : ℝ) : Test (F.K.hot u) a.Label :=
  ((t u).shift (F.depth + d)).pull r.code

@[simp] theorem hear_line (t : F.Cmd r) (u : F.K.V) (d : ℝ) :
    hear x r (some u) (line x r t d) = melted r t u d := by
  simp [hear,line,Assign.probe,cord,melted,Function.comp_def]; rfl

theorem hear_mold (g t) (e : Ties (hear x r v g) t) :
    ((spark v (slot x r)).mold v g (rod x r)).Same (glass x v t) := by
  refine ⟨.refl _, fun _ => map_zero (δ v),?_, fun u => render_rod ..⟩
  simpa only [Assign.mold,glass,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id] using! e

end Kiln

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

def batches (a : z.Reg) : Obj.{1} :=
  Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
    (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1))

/-- Internal bundle of tokens on wire. -/
abbrev Batch (a : z.Reg) : Type 1 := batches a

namespace Batch
variable (x : Batch a) (r : z.Voices a)

def scene (v : Mode z) : Scene v a := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Option (delta% (delta% (delta% ρ.1).1).2).K.V)
  (fun ρ => Mold (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Kiln.glass (delta% (delta% ρ.1).2) (delta% ρ.2) 0) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
  (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Option (delta% (delta% (delta% ρ.1).1).2).K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ =>
  Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) v) (scenes v a) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                             (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                             (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                             (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q26 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i)))
                                             (q12 : Rep q10.stage x q11) => have q24 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q10.run (q13.run i)))).K.V) (q15 : Rep q13.stage v q14) =>
                                             have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
                                             (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run i))) q16 (@Rep.reidx _ _ _ a.val _
                                             (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q13.run i)) q17
                                             (@Rep.reidx _ _ _ x q11 q12 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ q14 q18 q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Option ρ.2.K.V) (modes z) _ v _ q14 q16 q15 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run i))) q20 (Rep.reidx
                                             (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q13.stage
                                             ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => Mold ρ.1.1.1.2 ρ.2 ρ.1.1.2) (fun ρ => Kiln.glass ρ.1.2 ρ.2 0)
                                             (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push
                                             ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) v) (scenes v a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run i)))⟩, q5 (q10.run
                                             (q13.run i))⟩, q11 (q13.run i)⟩, q14 i⟩) q19 q22 :); (Transfer.doneBase q13.stage _ q23 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q24 :) :); (Transfer.discharge _ _
                                             (batches a) _ _ q9 q26 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                             (@Transfer.Prog.models_empty q1) q3)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q29 :)
                                           exact Transfer.doneClose _ _ q31))
def slot : Key (abc z) := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Key (letters
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Kiln.slot (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C)
  (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) r) (keys (abc z)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                                 (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                 have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                                 have q29 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
                                 (fun ρ => Voice ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage r q17) =>
                                 have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                                 (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _
                                 (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :);
                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :);
                                 have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q23 :);
                                 have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q24 :); have q26 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                 (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Key (letters ρ.1.1.1.2)) (fun ρ => Kiln.slot ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                 (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a)
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) r) (keys (abc z))
                                 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, q5 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩, q17 i⟩) q22 q25 :); (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _
                                 (Input.Voices z a) _ _ q15 q27 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q29 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
                               exact Transfer.doneClose _ _ q34))
def rod : Expr (socket a) := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Expr
  (letters (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (port (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Kiln.rod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Input.Voices z a) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) r) (exprs (socket a)) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                                    (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                                    have q31 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                    have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
                                    (fun ρ => Voice ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage r q17) =>
                                    have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
                                    (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _
                                    (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :);
                                    have q22 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q19 :);
                                    have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q23 :);
                                    have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q20 :); have q26 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z))
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q10.run (q16.run i))))⟩) (fun i => port (q2 (q4.run
                                    (q10.run (q16.run i)))) (q5 (q10.run (q16.run i)))) q24 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q16.stage
                                    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) (port ρ.1.1.1.2 ρ.1.1.2)) (fun ρ =>
                                    Kiln.rod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a) (Transfer.Prog.push
                                    ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) r) (exprs (socket a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, q5 (q10.run
                                    (q16.run i))⟩, q11 (q16.run i)⟩, q17 i⟩) q22 q27 :); (Transfer.doneBase q16.stage _ q28 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q15 q29 :) :); (Transfer.discharge _ _
                                    (batches a) _ _ q9 q31 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                    (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q34 :)
                                  exact Transfer.doneClose _ _ q36))

set_option maxHeartbeats 4000000 in
theorem footprint : (x.rod r).support ≤ {x.slot r} :=
  single_support (by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) (r : Voice capture_1), ∃ c, Kiln.rod x r = DFinsupp.single (Kiln.slot x r) c from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q4 := fixed Frame
                         let q8 := Input.shapes z
                         let q15 := batches a
                         let q22 := Input.Voices z a
                         let q50 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
                         let q51 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q22 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
                           (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q50 a.val) x) r
                         have q59 := fun (q24 : ShelfModel.Stage) => have q57 := (fun (q25 : ShelfModel.Sample → Frame) (q26 : Rep q24 z.f q25) => have q55 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Shape (q25
                           (q27.run i)).g) (q29 : Rep q27.stage a.val q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :);
                           have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q31 :); have q54 := (fun
                           (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q25 (q27.run (q33.run i))).C) (q28 (q33.run i))) (q35 : Rep q33.stage x q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                           Frame) q4 _ z.f _ (fun i => q25 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q26 q27) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                           (fun i => q28 (q33.run i)) q36 (@Rep.reidx _ q8 _ a.val q28 q29 q33) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q37 :); have q53 := (fun (q39 : Reidx q33.stage)
                           (q40 : (i : ShelfModel.Sample) → Voice (q28 (q33.run (q39.run i)))) (q41 : Rep q39.stage r q40) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q27) q33) q39 :); have q43 := (Transfer.Prog.models_push _
                           (fun ρ => Frame) q4 _ z.f _ (fun i => q25 (q27.run (q33.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q28
                           (q33.run (q39.run i))) q43 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q28 q29 q33) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q34
                           (q39.run i)) q44 (Rep.reidx q35 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q22 _ r _ q40 q45 q41 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q43 :);
                           have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q25 (q27.run (q33.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q47 :);
                           have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q48 :); have q52 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                           (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Key (letters ρ.1.1.1.2)) (fun ρ => Kiln.slot ρ.1.2 ρ.2) q51 (keys (abc z)) (fun i => ⟨⟨⟨⟨PUnit.unit, q25 (q27.run (q33.run (q39.run i)))⟩, q28
                           (q33.run (q39.run i))⟩, q34 (q39.run i)⟩, q40 i⟩) q46 q49 :); (Transfer.doneBase q39.stage _ q52 :) :); (Transfer.discharge _ _ q22 _ _ q38 q53 :) :); (Transfer.discharge _ _ q15 _ _ q32 q54 :) :);
                           (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ q4 _ z.f _ q25 (@Transfer.Prog.models_empty q24) q26)) q55 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Frame) q57 :)
                         let q66 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Key (letters ρ.2)) (keys (abc z)) q50 (slot x r)
                         have q103 := fun (q68 : ShelfModel.Stage) => have q101 := (fun (q69 : ShelfModel.Sample → Frame) (q70 : Rep q68 z.f q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q69
                           (@Transfer.Prog.models_empty q68) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q71 :); have q100 := (fun (q73 : Reidx q68) (q74 : (i : ShelfModel.Sample) → Shape (q69
                           (q73.run i)).g) (q75 : Rep q73.stage a.val q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q69 (q73.run i)) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q70 q73) :);
                           have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q74 q76 q75 :); have q78 := (@Transfer.Prog.rep_readType q73.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                           (Catalog.tokens ρ.1.2.C) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q50 a.val) (fun i => ⟨⟨PUnit.unit, q69 (q73.run i)⟩, q74 i⟩) q77 :); have q99 := (fun (q79 : Reidx q73.stage)
                           (q80 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q69 (q73.run (q79.run i))).C) (q74 (q79.run i))) (q81 : Rep q79.stage x q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                           (fun i => q69 (q73.run (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q70 q73) q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q74
                           (q79.run i)) q82 (@Rep.reidx _ q8 _ a.val q74 q75 q79) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q83 :); have q98 := (fun (q85 : Reidx q79.stage) (q86 : (i : ShelfModel.Sample) → Voice
                           (q74 (q79.run (q85.run i)))) (q87 : Rep q85.stage r q86) => have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q70 q73) q79) q85 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q69
                           (q73.run (q79.run (q85.run i)))) (@Transfer.Prog.models_empty q85.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q74 (q79.run (q85.run i))) q89
                           (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q74 q75 q79) q85) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q80 (q85.run i)) q90
                           (Rep.reidx q81 q85) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q22 _ r _ q86 q91 q87 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
                           letters (q69 (q73.run (q79.run (q85.run i))))) (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_read _ _ _ _ q50 _ (abc._proof_1 z) _ q89) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@socket._proof_1 z a) _ q90 :); have q95 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                           (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q69 (q73.run (q79.run (q85.run i))))⟩) (fun i => port (q69 (q73.run (q79.run (q85.run i)))) (q74 (q79.run
                           (q85.run i)))) q93 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q95 :); have q97 := (@Transfer.Prog.fits q85.stage
                           ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) (port ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Kiln.rod ρ.1.2 ρ.2) q51
                           (exprs (socket a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q69 (q73.run (q79.run (q85.run i)))⟩, q74 (q79.run (q85.run i))⟩, q80 (q85.run i)⟩, q86 i⟩) q92 q96 :); (Transfer.doneBase q85.stage _ q97 :) :);
                           (Transfer.discharge _ _ q22 _ _ q84 q98 :) :); (Transfer.discharge _ _ q15 _ _ q78 q99 :) :); (Transfer.discharge _ _ q8 _ _ q72 q100 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 2) Frame) q101 :)
                         have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q113 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                           (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q112 := (fun
                           (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q12.run i))).C) (q6 (q12.run i))) (q14 : Rep q12.stage x q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                           Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                           (fun i => q6 (q12.run i)) q16 (@Rep.reidx _ q8 _ a.val q6 q7 q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q17 :); have q111 := (fun (q19 : Reidx q12.stage)
                           (q20 : (i : ShelfModel.Sample) → Voice (q6 (q12.run (q19.run i)))) (q21 : Rep q19.stage r q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q19.run i))))
                           (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q19) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q19.run i))) q23
                           (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q12) q19) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q15 _ x _ (fun i => q13 (q19.run i)) q60
                           (Rep.reidx q14 q19) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q22 _ r _ q20 q61 q21 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q62 :);
                           have q64 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Key (letters ρ.2)) (keys (abc z)) q50 (slot x r) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q19.run i)))⟩) (fun i =>
                           Kiln.slot (q13 (q19.run i)) (q20 i)) q23 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q60 :); have q67 := (@Transfer.Prog.models_push q19.stage
                           ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters ρ.2)) (fun ρ => (letters ρ.1.2).Target) (targets (abc z)) q66 (socket a) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q19.run i)))⟩, Kiln.slot (q13
                           (q19.run i)) (q20 i)⟩) (fun i => port (q2 (q5.run (q12.run (q19.run i)))) (q6 (q12.run (q19.run i)))) q64 q65 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q62 :);
                           have q105 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters ρ.2)) × (letters ρ.1.2).Target) (fun ρ => Alphabet.Expr (letters ρ.1.1.2) ρ.2) (exprs (socket a))
                           (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters ρ.2)) (fun ρ => (letters ρ.1.2).Target) (targets (abc z)) q66 (socket a)) (rod x r) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run
                           (q19.run i)))⟩, Kiln.slot (q13 (q19.run i)) (q20 i)⟩, port (q2 (q5.run (q12.run (q19.run i)))) (q6 (q12.run (q19.run i)))⟩) (fun i => Kiln.rod (q13 (q19.run i)) (q20 i)) q67 q104 :);
                           have q106 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ c, ρ.2 = DFinsupp.single ρ.1.1.2 c) _ _ q105 :); have q109 := (fun (q107 : ShelfModel.Sample) => q0 (q2 (q5.run (q12.run (q19.run q107)))) (q6 (q12.run
                           (q19.run q107))) (q13 (q19.run q107)) (q20 q107) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q106 q109) :) :); (Transfer.discharge _ _ q22 _ _ q18 q111 :) :);
                           (Transfer.discharge _ _ q15 _ _ q11 q112 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
                           (@Transfer.Prog.models_empty q1) q3)) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q115 :)
                         exact Transfer.doneClose _ _ q117); clear x r footprint; intro capture capture x r); exact ⟨_,rfl⟩)

/-- Batch with voice admissible for Engine variable. -/
def Sings := (stock z).OpenKey (x.slot r)

/-- Batch plan. No claims; output label projected from variable. -/
def rawPlan (h : x.Sings r) : Plan a :=
  ⟨⊥,x.rod r,(stock z).ok_bot,good_single h (x.footprint r)⟩

theorem legal_rawPlan : Legal (@rawPlan z) := by unfold rawPlan; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → (Input.sig z).Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El
                                                   (↑J_1 ⟶ᵢ ↑J)) (x_1 : (j : Obj.El ↑J_1) → Batch (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : Obj.El ↑J_2) → Obj.El (Input.Voices z
                                                   (x (ieval r (ieval r_1 j))))) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : Obj.El ↑J_3), Sings (x_1 (ieval r_1 (ieval r_2 j))) (x_2
                                                   (ieval r_2 j))) (a : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_mk J_3) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun
                                                   (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => (letters ρ.1.2).Target) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                   ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame)
                                                   (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3))))))))) (legal_auto ⊥ J_3)) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                                   (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) => Alphabet.Expr
                                                   (letters ρ.1.1.1.2) (port ρ.1.1.1.2 ρ.1.1.2)) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) => Kiln.rod ρ.1.2 ρ.2)
                                                   (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                                                   (Catalog.tokens ρ.1.2.C) ρ.2) => Voice ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Bundle
                                                   (Catalog.tokens ρ.1.2.C) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun
                                                   (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                   (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun
                                                   (i : Obj.El ↑J_3) {z : Input} => Budget.ok_bot (stock z))) (plot_proof fun (i : Obj.El ↑J_3) =>
  (fun {z : Input} {a : (Input.sig z).Wire} (x : Batch a) (r : Obj.El (Input.Voices z a)) (h : Sings x r) => good_single h (footprint x r)) (x_1 (ieval r_1 (ieval r_2 i))) (x_2 (ieval r_2 i)) (x_3 i))

variable {r}

def glazed (h : x.Sings r) {g : Guard (abc z)} (hg : (stock z).Ok g) : Plan a :=
  (x.rawPlan r h).plus hg

theorem legal_glazed : Legal (@glazed z) := by unfold glazed; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_plus J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (letters ρ.1.2).Target)
                                                 (fun ρ => port ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                 (fixed Frame) Transfer.Prog.empty z.2) J_5) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                 (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_rawPlan J_5)
                                                 (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5)
                                                 (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                 (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                 (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app
                                                 (legal_ieval_const r_4 J_5) (plot_id J_5)))) (plot_proof fun i => x_5 i)

theorem glazed_g (h : x.Sings r) {g : Guard (abc z)} (hg : (stock z).Ok g) :
    (x.glazed h hg).g = g := bot_sup_eq _

variable {x}

set_option maxHeartbeats 4000000 in
theorem depicts_single (ω : Oracle.Eye) {v : Mode z} {m : Scene v a} (h : x.Sings r)
    (E : Plan a) (g) (eg : E.g = g) (ex : E.x = x.rod r) (s : root g ≤ {x.slot r})
    (t : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.2)) × Voice
      (delta% (delta% ρ.1).2)) × Finset (Alphabet.Claim (letters (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Mold (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => ∃ u, Ties (Kiln.hear (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% ρ.1).2)) u ∧ (delta% ρ.2) = Kiln.glass (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) u) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens
      (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) × Finset (Alphabet.Claim (letters (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) (fun ρ => Mold
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (scenes v a) (Transfer.Prog.push
      ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Finset
      (Alphabet.Claim (letters (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) (HFinset (claims (abc z))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Shape
      (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Input.Voices z a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option
      (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V)
      (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
      (delta% z.2)) v) (delta% a.1)) x) r) g) m))) :
    Depicts ω m E := by
  refine ⟨_,_,(free_coal ω v h).down ?_,?_⟩
  · rw [Plan.foot,ex,eg]; exact sup_le s (x.footprint r)
  · rw [Plan.shoot,ex,eg]
    (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1} (g : Finset (Alphabet.Claim
       (letters capture))) {m : Mold capture v capture_1}, (∃ u, Ties (Kiln.hear x r v g) u ∧ m = Kiln.glass x v u) → Mold.Same (Assign.mold (spark v (Kiln.slot x r)) v g (Kiln.rod x r)) m from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q11 := Input.shapes z
        let q18 := batches a
        let q25 := Input.Voices z a
        let q34 := HFinset (claims (abc z))
        let q58 := slot x r
        let q59 := fuel v q58
        let q60 := coal v q58
        have q91 := fun (q61 : ShelfModel.Stage) => have q89 := (fun (q62 : ShelfModel.Sample → Frame) (q63 : Rep q61 z.f q62) => have q87 := (fun (q64 : Reidx q61) (q65 : (i : ShelfModel.Sample) → Shape (q62 (q64.run i)).g)
          (q66 : Rep q64.stage a.val q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q62 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q63 q64) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q65 q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q68 :); have q86 := (fun
          (q70 : Reidx q64.stage) (q71 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q62 (q64.run (q70.run i))).C) (q65 (q70.run i))) (q72 : Rep q70.stage x q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q62 (q64.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q63 q64) q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q65 (q70.run i)) q73
          (@Rep.reidx _ q11 _ a.val q65 q66 q70) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q74 :); have q85 := (fun (q76 : Reidx q70.stage) (q77 : (i : ShelfModel.Sample) → Voice (q65 (q70.run (q76.run i))))
          (q78 : Rep q76.stage r q77) => have q79 := (Rep.reidx (Rep.reidx (Rep.reidx q63 q64) q70) q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q62 (q64.run (q70.run (q76.run i))))
          (@Transfer.Prog.models_empty q76.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q65 (q70.run (q76.run i))) q80 (@Rep.reidx _ q11 _ a.val _
          (@Rep.reidx _ q11 _ a.val q65 q66 q70) q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q71 (q76.run i)) q81 (Rep.reidx q72 q76) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ q77 q82 q78 :); have q84 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Key (letters ρ.1.1.1.2)) (fun ρ => Kiln.slot ρ.1.2 ρ.2) _ (keys (abc z)) _ q83
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q80))) :);
          (Transfer.doneBase q76.stage _ q84 :) :); (Transfer.discharge _ _ q25 _ _ q75 q85 :) :); (Transfer.discharge _ _ q18 _ _ q69 q86 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q61 _ _ _ _
          (@Transfer.Prog.models_push q61 (PUnit.{1}) _ q4 _ z.f _ q62 (@Transfer.Prog.models_empty q61) q63)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 2) Frame) q89 :)
        let q97 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        let q98 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q97 v
        let q101 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 q97 a.val
        let q104 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) q101 q59
        have q143 := fun (q108 : ShelfModel.Stage) => have q141 := (fun (q109 : ShelfModel.Sample → Frame) (q110 : Rep q108 z.f q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q109
          (@Transfer.Prog.models_empty q108) q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q111 :); have q140 := (fun (q113 : Reidx q108) (q114 : (i : ShelfModel.Sample) → Shape (q109 (q113.run i)).g)
          (q115 : Rep q113.stage a.val q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q109 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q110 q113) :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q114 q116 q115 :); have q118 := (@Transfer.Prog.rep_readType q113.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q101 (fun i => ⟨⟨PUnit.unit, q109 (q113.run i)⟩, q114 i⟩) q117 :); have q139 := (fun (q119 : Reidx q113.stage) (q120 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q109 (q113.run
          (q119.run i))).C) (q114 (q119.run i))) (q121 : Rep q119.stage x q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q109 (q113.run (q119.run i))) (@Transfer.Prog.models_empty q119.stage)
          (Rep.reidx (Rep.reidx q110 q113) q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q114 (q119.run i)) q122 (@Rep.reidx _ q11 _ a.val q114 q115 q119) :);
          have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q123 :); have q138 := (fun (q125 : Reidx q119.stage) (q126 : (i : ShelfModel.Sample) → Voice (q114 (q119.run (q125.run i)))) (q127 : Rep q125.stage r q126) =>
          have q128 := (Rep.reidx (Rep.reidx (Rep.reidx q110 q113) q119) q125 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q109 (q113.run (q119.run (q125.run i))))
          (@Transfer.Prog.models_empty q125.stage) q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q114 (q119.run (q125.run i))) q129 (@Rep.reidx _ q11 _ a.val _
          (@Rep.reidx _ q11 _ a.val q114 q115 q119) q125) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q120 (q125.run i)) q130 (Rep.reidx q121 q125) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ q126 q131 q127 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q130 :); have q134 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q109 (q113.run (q119.run (q125.run i))))) (@Transfer.Prog.models_empty q125.stage) (@Transfer.Prog.rep_read _ _ _ _ q97 _ (abc._proof_1 z) _ q129) :);
          have q135 := (@Transfer.Prog.models_push q125.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a)
          (fun i => ⟨PUnit.unit, letters (q109 (q113.run (q119.run (q125.run i))))⟩) (fun i => port (q109 (q113.run (q119.run (q125.run i)))) (q114 (q119.run (q125.run i)))) q134 q133 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Expr ρ.1.2 ρ.2) _ _ q135 :); have q137 := (@Transfer.Prog.fits q125.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr
          (letters ρ.1.1.1.2) (port ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Kiln.rod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q25
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 q101 x) r) (exprs (socket a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q109 (q113.run (q119.run (q125.run i)))⟩, q114 (q119.run
          (q125.run i))⟩, q120 (q125.run i)⟩, q126 i⟩) q132 q136 :); (Transfer.doneBase q125.stage _ q137 :) :); (Transfer.discharge _ _ q25 _ _ q124 q138 :) :); (Transfer.discharge _ _ q18 _ _ q118 q139 :) :);
          (Transfer.discharge _ _ q11 _ _ q112 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 (Type 2) Frame) q141 :)
        let q147 := rawShoot q60 v g (rod x r)
        have q165 := fun (q1 : ShelfModel.Stage) => have q163 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q161 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Option (q2 (q5.run i)).K.V)
          (q7 : Rep q5.stage v q6) => have q159 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run i))).g) (q10 : Rep q8.stage a.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q9 q12 q10 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q158 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q8.run
          (q15.run i)))).C) (q9 (q15.run i))) (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run i)) q19 (@Rep.reidx _ q11 _ a.val q9 q10 q15) :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q20 :); have q157 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Voice (q9 (q15.run (q22.run i)))) (q24 : Rep q22.stage r q23) =>
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q8) q15) q22)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q8.run (q15.run (q22.run i))))))
          (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims
          (abc z)) _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run i))))))) (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q29 :);
          have q156 := (fun (q31 : Reidx q22.stage) (q32 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q31.run i))))))))) (q33 : Rep q31.stage g q32) => have q35 := (Rep.reidx
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q6 q7 q8) q15) q22) q31 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q31.run i))))))
          (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
          (modes z) _ v _ (fun i => q6 (q8.run (q15.run (q22.run (q31.run i))))) q36 q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q31.run i)))) q37
          (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q9 q10 q15) q22) q31) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q38 :); have q155 := (fun
          (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → Mold (q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run i))))))) (q6 (q8.run (q15.run (q22.run (q31.run (q40.run i)))))) (q9 (q15.run (q22.run (q31.run (q40.run i))))))
          (q42 : Rep q40.stage m q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage)
          (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22) q31) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _
          (fun i => q6 (q8.run (q15.run (q22.run (q31.run (q40.run i)))))) q43 (@Rep.reidx _ _ _ v _ q35 q40) :); have q45 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val _
          (@Rep.reidx _ q11 _ a.val q9 q10 q15) q22) q31) q40 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q31.run (q40.run i))))) q44 q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) q18 _ x _ (fun i => q16 (q22.run (q31.run (q40.run i)))) q46 (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _
          (@Rep.reidx _ q18 _ x q16 q17 q22) q31) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ (fun i => q23 (q31.run (q40.run i))) q47 (@Rep.reidx _ q25 _ r _
          (@Rep.reidx _ q25 _ r q23 q24 q31) q40) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) q34 _ g _ (fun i => q32 (q40.run i)) q48 (@Rep.reidx _ q34 _ g q32 q33 q40) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Mold ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2) (scenes v a) _ m _ q41 q49 q42 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ u, Ties
          (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u ∧ ρ.2 = Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u) _ _ q50 :); have q154 := (fun (q52 : Reidx q40.stage) (q53 : ∀ (i : ShelfModel.Sample), ∃ u, Ties (Kiln.hear (q16 (q22.run (q31.run
          (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))) (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) (q32 (q40.run (q52.run i)))) u ∧ q41 (q52.run i) = Kiln.glass (q16 (q22.run (q31.run (q40.run
          (q52.run i))))) (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) u) => have q54 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q8) q15) q22) q31) q40) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))))
          (@Transfer.Prog.models_empty q52.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) q55
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ q35 q40) q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q31.run (q40.run (q52.run i)))))) q56
          (@Rep.reidx _ q11 _ a.val _ q45 q52) :); have q92 := (Rep.reidx (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q22) q31) q40) q52 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q31.run (q40.run (q52.run i)))))) q55 (@Rep.reidx _ q11 _ a.val _ q45 q52) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q16 (q22.run (q31.run (q40.run (q52.run i))))) q93 q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ (fun i => q23 (q31.run (q40.run
          (q52.run i)))) q94 (@Rep.reidx _ q25 _ r _ (@Rep.reidx _ q25 _ r _ (@Rep.reidx _ q25 _ r q23 q24 q31) q40) q52) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q95 :);
          have q99 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) q98 q58 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run
          (q31.run (q40.run (q52.run i)))))))⟩, q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))⟩) (fun i => Kiln.slot (q16 (q22.run (q31.run (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i))))) q56 q96 :);
          have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@fuel._proof_1 z v q58) _ q99 :); have q102 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (beds z) q101 q59 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i)))))))⟩, q9 (q15.run (q22.run (q31.run (q40.run (q52.run i)))))⟩) (fun i => temper (q6 (q8.run
          (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) (Kiln.slot (q16 (q22.run (q31.run (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))))) q93 q100 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
          (@coal._proof_1 z v q58) _ q99 :); have q105 := (@Transfer.Prog.models_push q52.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2) (firings q59) q104 q60
          (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i)))))))⟩, q9 (q15.run (q22.run (q31.run (q40.run (q52.run i)))))⟩, temper (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i)))))))
          (Kiln.slot (q16 (q22.run (q31.run (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))))⟩) (fun i => spark (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) (Kiln.slot (q16 (q22.run (q31.run (q40.run
          (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))))) q102 q103 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.1.2.K.V) (modes z) _ v _ (fun i => q6 (q8.run (q15.run (q22.run (q31.run (q40.run
          (q52.run i))))))) q105 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ q35 q40) q52) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) q34 _ g _ (fun i => q32 (q40.run
          (q52.run i))) q106 (@Rep.reidx _ q34 _ g _ (@Rep.reidx _ q34 _ g q32 q33 q40) q52) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q143) _ q95 :); have q145 := (@Transfer.Prog.models_push q52.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Assign ρ.2) × Option ρ.1.1.1.2.K.V) × Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (fun ρ => Alphabet.Expr
          (letters ρ.1.1.1.1.1.2) (port ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)) (exprs (socket a)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × Assign ρ.2) × Option ρ.1.1.1.2.K.V) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) q34 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × Assign ρ.2) (fun ρ => Option ρ.1.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Assign ρ.2)
          (firings q59) q104 q60) v) g) (rod x r) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i)))))))⟩, q9 (q15.run (q22.run (q31.run (q40.run (q52.run i)))))⟩, temper (q6 (q8.run (q15.run
          (q22.run (q31.run (q40.run (q52.run i))))))) (Kiln.slot (q16 (q22.run (q31.run (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))))⟩, spark (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) (Kiln.slot
          (q16 (q22.run (q31.run (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))))⟩, q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))⟩, q32 (q40.run (q52.run i))⟩) (fun i => Kiln.rod (q16 (q22.run (q31.run
          (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i))))) q107 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawShoot._proof_1 z a q59 q60 v g (rod x r)) _ q145 :);
          have q148 := (@Transfer.Prog.models_push q52.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes v a) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q11 q98 a.val) q147 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i)))))))⟩, q6 (q8.run (q15.run (q22.run
          (q31.run (q40.run (q52.run i))))))⟩, q9 (q15.run (q22.run (q31.run (q40.run (q52.run i)))))⟩) (fun i => Assign.mold (spark (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) (Kiln.slot (q16 (q22.run (q31.run
          (q40.run (q52.run i))))) (q23 (q31.run (q40.run (q52.run i)))))) (q6 (q8.run (q15.run (q22.run (q31.run (q40.run (q52.run i))))))) (q32 (q40.run (q52.run i))) (Kiln.rod (q16 (q22.run (q31.run (q40.run (q52.run i))))) (q23 (q31.run
          (q40.run (q52.run i)))))) q57 q146 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes v a) _ m _ (fun i => q41 (q52.run i)) q148 (@Rep.reidx _ _ _ m q41 q42 q52) :);
          have q150 := (Transfer.Prog.tr_readProp _ (fun ρ => Mold.Same ρ.1.2 ρ.2) _ _ q149 :); have q152 := (fun (q151 : ShelfModel.Sample) => q0 _ _ _ (q53 q151) :); (Transfer.doneBase q52.stage _ (Transfer.finish
          (Scene.Same q147 m) _ q150 q152) :) :); (Transfer.dischargeProof _ _ _ t _ q51 q154 :) :); (Transfer.discharge _ _ (scenes v a) _ _ q39 q155 :) :); (Transfer.discharge _ _ q34 _ _ q30 q156 :) :);
          (Transfer.discharge _ _ q25 _ _ q21 q157 :) :); (Transfer.discharge _ _ q18 _ _ q14 q158 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q159 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q163 :)
        exact Transfer.doneClose _ _ q165); clear x r depicts_single v m h g eg ex s t; intro capture v capture x r g m t)
    obtain ⟨_,t,rfl⟩ := t; exact Kiln.hear_mold _ _ _ _ _ t

set_option maxHeartbeats 4000000 in
/-- Batch plan depiction: empty test, output batch label itself. -/
theorem depicts_raw (ω : Oracle.Eye) (v : Mode z) (h : x.Sings r) :
    Depicts ω (x.scene v) (x.rawPlan r h) := by
  refine depicts_single ω h _ ⊥ rfl rfl ?_ ?_
  · (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1} ⦃i : Alphabet.Key (letters capture)⦄, Membership.mem (γ := Finset (Alphabet.Key (letters capture)))
       (roots ∅) i → Membership.mem (γ := Finset (Alphabet.Key (letters capture))) {Kiln.slot x r} i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        let q26 := keys (abc z)
        have q33 := @HFinset.instEmptyCollectionEl._proof_1 (claims (abc z))
        let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q26
        have q74 := fun (q43 : ShelfModel.Stage) => have q72 := (fun (q44 : ShelfModel.Sample → Frame) (q45 : Rep q43 z.f q44) => have q70 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Shape (q44 (q46.run i)).g)
          (q48 : Rep q46.stage a.val q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q44 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q47 q49 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q50 :); have q69 := (fun
          (q52 : Reidx q46.stage) (q53 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q44 (q46.run (q52.run i))).C) (q47 (q52.run i))) (q54 : Rep q52.stage x q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q44 (q46.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q45 q46) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q47 (q52.run i)) q55
          (@Rep.reidx _ q8 _ a.val q47 q48 q52) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q56 :); have q67 := (fun (q58 : Reidx q52.stage) (q59 : (i : ShelfModel.Sample) → Voice (q47 (q52.run (q58.run i))))
          (q60 : Rep q58.stage r q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q46) q52) q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q44 (q46.run (q52.run (q58.run i))))
          (@Transfer.Prog.models_empty q58.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q47 (q52.run (q58.run i))) q62 (@Rep.reidx _ q8 _ a.val _
          (@Rep.reidx _ q8 _ a.val q47 q48 q52) q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q53 (q58.run i)) q63 (Rep.reidx q54 q58) :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q59 q64 q60 :); have q66 := (Transfer.Prog.fits _ (fun ρ => Alphabet.Key (letters ρ.1.1.1.2)) (fun ρ => Kiln.slot ρ.1.2 ρ.2) _ q26 _ q65
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q62))) :);
          (Transfer.doneBase q58.stage _ q66 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q57 q67 :) :); (Transfer.discharge _ _ (batches a) _ _ q51 q69 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _
          (@Transfer.Prog.models_push q43 (PUnit.{1}) _ q4 _ z.f _ q44 (@Transfer.Prog.models_empty q43) q45)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 2) Frame) q72 :)
        have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q93 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q92 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle
          (Catalog.tokens (q2 (q5.run (q12.run i))).C) (q6 (q12.run i))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run i)) q15 (@Rep.reidx _ q8 _ a.val q6 q7 q12) :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q16 :); have q90 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Voice (q6 (q12.run (q18.run i)))) (q20 : Rep q18.stage r q19) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) :);
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q12.run (q18.run i)))))
          (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q23 :); have q84 := (fun (q25 : Obj.El q26) (q27 : Reidx q18.stage)
          (q28 : (i : ShelfModel.Sample) → Alphabet.Key (letters (q2 (q5.run (q12.run (q18.run (q27.run i))))))) (q29 : Rep q27.stage q25 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
          (fun i => letters (q2 (q5.run (q12.run (q18.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) q27))) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q30 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q26 _ (fun i => Alphabet.Key (letters (q2 (q5.run (q12.run (q18.run (q27.run i))))))) (@Transfer.Prog.models_empty q27.stage) q31 :);
          have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q30)) :); have q35 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q12) q18) q27 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q18.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) (HFinset (claims (abc z))) _ ⊥ _ (fun i => ∅) q36 q34 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z ⊥) _ q37 :);
          have q40 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset q26) q39 (root ⊥) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q5.run (q12.run (q18.run (q27.run i))))))⟩) (fun i =>
          roots ∅) q32 q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q26 _ q25 _ q28 q40 q29 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q41 :); have q75 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q18.run (q27.run i)))) q36 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q12) q18) q27) :); have q76 := (Transfer.Prog.models_push _
          (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q13 (q18.run (q27.run i))) q75 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q27) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
          Voice ρ.1.2) (Input.Voices z a) _ r _ (fun i => q19 (q27.run i)) q76 (Rep.reidx q20 q27) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q77 :); have q79 := (@Transfer.Prog.models_push q27.stage
          ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q26 q39 (slot x r) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q5.run (q12.run (q18.run (q27.run i))))))⟩) (fun i => Kiln.slot (q13 (q18.run (q27.run i))) (q19
          (q27.run i))) q32 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q26 (slot x r)) _ q79 :); have q81 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Type 1) (fun ρ =>
          Finset ρ.2) (HFinset q26) q39 ({slot x r}) (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q5.run (q12.run (q18.run (q27.run i))))))⟩) (fun i => {Kiln.slot (q13 (q18.run (q27.run i))) (q19 (q27.run i))}) q32 q80 :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q26 _ q25 _ q28 q81 q29 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q82 :); (Transfer.tr_arrow _ _ _ _ q42 q83 :) :);
          have q85 := (Transfer.tr_all q26 _ (fun ⦃i : Obj.El q26⦄ => Membership.mem (γ := Obj.El (HFinset q26)) (root ⊥) i → Membership.mem (γ := Obj.El (HFinset q26)) {slot x r} i) (fun (i : ShelfModel.Sample) ⦃i_1 : Alphabet.Key (letters
          (q2 (q5.run (q12.run (q18.run i)))))⦄ => Membership.mem (γ := Finset (Alphabet.Key (letters (q2 (q5.run (q12.run (q18.run i))))))) (roots ∅) i_1 → Membership.mem (γ := Finset (Alphabet.Key (letters (q2 (q5.run (q12.run
          (q18.run i))))))) {Kiln.slot (q13 (q18.run i)) (q19 i)} i_1) q24 q84 :); have q88 := (fun (q86 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run (q18.run q86)))) (q6 (q12.run (q18.run q86))) (q13 (q18.run q86)) (q19 q86) :);
          (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q85 q88) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q17 q90 :) :); (Transfer.discharge _ _ (batches a) _ _ q11 q92 :) :); (Transfer.discharge _ _ q8 _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q95 :)
        exact Transfer.doneClose _ _ q97); clear x r depicts_raw h; intro capture capture x r); simp [roots]
  · (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1}, ∃ u, Ties
       (Kiln.hear x r v ∅) u ∧ Kiln.glass x v 0 = Kiln.glass x v u from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := modes z
        let q12 := Input.shapes z
        let q19 := batches a
        let q33 := claims (abc z)
        let q64 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        have q73 := fun (q40 : ShelfModel.Stage) => have q71 := (fun (q41 : ShelfModel.Sample → Frame) (q42 : Rep q40 z.f q41) => have q69 := (fun (q43 : Reidx q40) (q44 : (i : ShelfModel.Sample) → Shape (q41 (q43.run i)).g)
          (q45 : Rep q43.stage a.val q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q41 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q42 q43) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q12 _ a.val _ q44 q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q47 :); have q68 := (fun
          (q49 : Reidx q43.stage) (q50 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q41 (q43.run (q49.run i))).C) (q44 (q49.run i))) (q51 : Rep q49.stage x q50) => have q66 := (fun (q52 : Reidx q49.stage)
          (q53 : (i : ShelfModel.Sample) → Option (q41 (q43.run (q49.run (q52.run i)))).K.V) (q54 : Rep q52.stage v q53) => have q55 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q43) q49) q52 :); have q56 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q4 _ z.f _ (fun i => q41 (q43.run (q49.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q12 _ a.val _ (fun i => q44 (q49.run
          (q52.run i))) q56 (@Rep.reidx _ q12 _ a.val _ (@Rep.reidx _ q12 _ a.val q44 q45 q49) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q19 _ x _ (fun i => q50 (q52.run i)) q57
          (@Rep.reidx _ q19 _ x q50 q51 q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q8 _ v _ q53 q58 q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ q53 q56 q54 :);
          have q61 := (Rep.reidx (@Rep.reidx _ q12 _ a.val q44 q45 q49) q52 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q12 _ a.val _ (fun i => q44 (q49.run (q52.run i))) q60 q61 :);
          have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q62 :); have q65 := (@Transfer.Prog.fits q52.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => Mold ρ.1.1.1.2 ρ.2 ρ.1.1.2) (fun ρ => Kiln.glass ρ.1.2 ρ.2 0) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) q12 q64 a.val) x) v) (scenes v a) (fun i => ⟨⟨⟨⟨PUnit.unit, q41 (q43.run (q49.run (q52.run i)))⟩, q44 (q49.run (q52.run i))⟩, q50 (q52.run i)⟩, q53 i⟩) q59 q63 :); (Transfer.doneBase q52.stage _ q65 :) :);
          (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q42 q43) q49))) q66 :) :);
          (Transfer.discharge _ _ q19 _ _ q48 q68 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q40 _ _ _ _ (@Transfer.Prog.models_push q40 (PUnit.{1}) _ q4 _ z.f _ q41
          (@Transfer.Prog.models_empty q40) q42)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 2) Frame) q71 :)
        have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q89 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Option (q2 (q5.run i)).K.V)
          (q7 : Rep q5.stage v q6) => have q87 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage a.val q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q12 _ a.val _ q10 q13 q11 :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q86 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q9.run
          (q16.run i)))).C) (q10 (q16.run i))) (q18 : Rep q16.stage x q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q12 _ a.val _ (fun i => q10 (q16.run i)) q20 (@Rep.reidx _ q12 _ a.val q10 q11 q16) :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q21 :); have q84 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → Voice (q10 (q16.run (q23.run i)))) (q25 : Rep q23.stage r q24) =>
          have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q16) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q16.run (q23.run i)))))
          (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v q6 q7 q9) q16) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q6
          (q9.run (q16.run (q23.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q12 _ a.val _ (fun i => q10 (q16.run (q23.run i))) q29 (@Rep.reidx _ q12 _ a.val _
          (@Rep.reidx _ q12 _ a.val q10 q11 q16) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) q19 _ x _ (fun i => q17 (q23.run i)) q30 (@Rep.reidx _ q19 _ x q17 q18 q23) :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q24 q31 q25 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q9.run (q16.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Claim ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q33 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q9.run (q16.run (q23.run i)))))))
          (@Transfer.Prog.models_empty q23.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 q33) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
          (letters ρ.1.1.1.1.2))) (HFinset q33) _ ⊥ _ (fun i => ∅) q32 q38 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q12 _ a.val _ (fun i => q10 (q16.run (q23.run i))) q27 (@Rep.reidx _ q12 _ a.val _
          (@Rep.reidx _ q12 _ a.val q10 q11 q16) q23) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q19 _ x _ (fun i => q17 (q23.run i)) q74 (Rep.reidx q18 q23) :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q16.run (q23.run i)))) q75 q28 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q76 :);
          have q78 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) × Finset (Alphabet.Claim
          (letters ρ.1.1.1.1.2))) (fun ρ => Mold ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2) (scenes v a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle
          (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (HFinset q33) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle
          (Catalog.tokens ρ.1.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) q19
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 q64 v) a.val) x) r) ⊥) (scene x v) (fun i =>
          ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q16.run (q23.run i))))⟩, q6 (q9.run (q16.run (q23.run i)))⟩, q10 (q16.run (q23.run i))⟩, q17 (q23.run i)⟩, q24 i⟩, ∅⟩) (fun i => Kiln.glass (q17 (q23.run i)) (q6 (q9.run (q16.run
          (q23.run i)))) 0) q39 q77 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ u, Ties (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u ∧ ρ.2 = Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u) _ _ q78 :); have q82 := (fun
          (q80 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run (q16.run (q23.run q80))))) (q6 (q9.run (q16.run (q23.run q80)))) (q10 (q16.run (q23.run q80))) (q17 (q23.run q80)) (q24 q80) :); (Transfer.doneBase q23.stage _
          (Transfer.finish _ _ q79 q82) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q22 q84 :) :); (Transfer.discharge _ _ q19 _ _ q15 q86 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q87 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q91 :)
        exact Transfer.doneClose _ _ q93); clear x r depicts_raw v h; intro capture v capture x r); exact ⟨_,by rw [Kiln.hear_empty],rfl⟩

def after (x : Batch a) (v : Mode z) (d : ℝˢ) : Scene v a :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Option (delta% (delta% (delta% ρ.1).1).2).K.V) × ℝ) (fun ρ => Mold
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Kiln.glass (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (Test.exact (hurdle
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2) - DFunLike.coe (δ (delta% (delta% ρ.1).2)) (delta% ρ.2)) _root_.id)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Option (delta% (delta% (delta% ρ.1).1).2).K.V) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Option (delta% (delta% (delta% ρ.1).1).2).K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ =>
    Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) v) d) (scenes v a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q31 := (fun
         (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q29 := (fun (q13 : Reidx q10.stage)
         (q14 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q10.run (q13.run i)))).K.V) (q15 : Rep q13.stage v q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run
         (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run
         (q13.run i))) q18 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q11 (q13.run i)) q19
         (@Rep.reidx _ _ _ x q11 q12 q13) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ q14 q20 q15 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
         (modes z) _ v _ q14 q18 q15 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run i))) q23 (Rep.reidx (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :);
         have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q24 :); have q27 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q13.stage d q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
         (fixed ℝ) _ d _ q16 q21 q17 :); have q26 := (@Transfer.Prog.fits q13.stage ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Option ρ.1.1.2.K.V) × ℝ) (fun ρ =>
         Mold ρ.1.1.1.1.2 ρ.1.2 ρ.1.1.1.2) (fun ρ => Kiln.glass ρ.1.1.2 ρ.1.2 (Test.exact (hurdle ρ.1.1.1.1.2 ρ.1.2 - DFunLike.coe (δ ρ.1.2) ρ.2) _root_.id)) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) v) d) (scenes v a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
         (q13.run i)))⟩, q5 (q10.run (q13.run i))⟩, q11 (q13.run i)⟩, q14 i⟩, q16 i⟩) q22 q25 :); (Transfer.doneBase q13.stage _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℝ) q27 :) :);
         (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q29 :) :);
         (Transfer.discharge _ _ (batches a) _ _ q9 q31 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q34 :)
       exact Transfer.doneClose _ _ q36))

set_option maxHeartbeats 4000000 in
/-- Zone killed by roll depicted using earlier tap (hot). -/
theorem depicts_lost (ω : Oracle.Eye) (v : Mode z) (h : x.Sings r) (d : Tick z.G) :
    Depicts ω (x.after v d.val) ((x.rawPlan r h).lost d) := by
  refine depicts_single ω h _ {see (seeAll a) (-d.val) (x.rod r)} (bot_sup_eq _) rfl
    (by simpa only [root_see] using x.footprint r) ?_
  (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} {r : Voice capture_1} (capture_2 : ℝ), ∃ u, Ties
     (Kiln.hear x r v {{ target := port capture capture_1, sensor := eye capture capture_1, offset := -capture_2, expr := Kiln.rod x r }}) u ∧ Kiln.glass x v (Test.exact (hurdle capture v - DFunLike.coe
     (δ v) capture_2) _root_.id) = Kiln.glass x v u from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Input.shapes z
      let q25 := d.val
      let q33 := claims (abc z)
      let q34 := see (seeAll a) (-q25) (rod x r)
      have q39 := @see._proof_1 (abc z) (socket a) (seeAll a) (-q25) (rod x r)
      have q82 := fun (q47 : ShelfModel.Stage) => have q80 := (fun (q48 : ShelfModel.Sample → Frame) (q49 : Rep q47 z.f q48) => have q78 := (fun (q50 : Reidx q47) (q51 : (i : ShelfModel.Sample) → Shape (q48 (q50.run i)).g)
        (q52 : Rep q50.stage a.val q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q48 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q49 q50) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q51 q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q54 :); have q77 := (fun
        (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q48 (q50.run (q56.run i))).C) (q51 (q56.run i))) (q58 : Rep q56.stage x q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q48 (q50.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q49 q50) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q51
        (q56.run i)) q59 (@Rep.reidx _ q10 _ a.val q51 q52 q56) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q60 :); have q75 := (fun (q62 : Reidx q56.stage) (q63 : (i : ShelfModel.Sample) → Voice (q51 (q56.run
        (q62.run i)))) (q64 : Rep q62.stage r q63) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q49 q50) q56) q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q48 (q50.run (q56.run
        (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q51 (q56.run (q62.run i))) q66 (@Rep.reidx _ q10 _ a.val _
        (@Rep.reidx _ q10 _ a.val q51 q52 q56) q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q57 (q62.run i)) q67 (Rep.reidx q58 q62) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q63 q68 q64 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q48 (q50.run
        (q56.run (q62.run i))))) (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q66) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q67 :);
        have q72 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a)
        (fun i => ⟨PUnit.unit, letters (q48 (q50.run (q56.run (q62.run i))))⟩) (fun i => port (q48 (q50.run (q56.run (q62.run i)))) (q51 (q56.run (q62.run i)))) q70 q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q72 :); have q74 := (@Transfer.Prog.fits q62.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr
        (letters ρ.1.1.1.2) (port ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Kiln.rod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) r) (exprs (socket a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q48 (q50.run (q56.run (q62.run i)))⟩, q51 (q56.run (q62.run i))⟩, q57
        (q62.run i)⟩, q63 i⟩) q69 q73 :); (Transfer.doneBase q62.stage _ q74 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q61 q75 :) :); (Transfer.discharge _ _ (batches a) _ _ q55 q77 :) :); (Transfer.discharge _ _ q10 _ _
        (@Transfer.Prog.rep_readType q47 _ _ _ _ (@Transfer.Prog.models_push q47 (PUnit.{1}) _ _ _ z.f _ q48 (@Transfer.Prog.models_empty q47) q49)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Frame) q80 :)
      have q128 := fun (q91 : ShelfModel.Stage) => have q126 := (fun (q92 : ShelfModel.Sample → Frame) (q93 : Rep q91 z.f q92) => have q124 := (fun (q94 : Reidx q91) (q95 : (i : ShelfModel.Sample) → Shape (q92 (q94.run i)).g)
        (q96 : Rep q94.stage a.val q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q92 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q93 q94) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q95 q97 q96 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q98 :); have q123 := (fun
        (q100 : Reidx q94.stage) (q101 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q92 (q94.run (q100.run i))).C) (q95 (q100.run i))) (q102 : Rep q100.stage x q101) => have q121 := (fun (q103 : Reidx q100.stage)
        (q104 : (i : ShelfModel.Sample) → Option (q92 (q94.run (q100.run (q103.run i)))).K.V) (q105 : Rep q103.stage v q104) => have q108 := (Rep.reidx (Rep.reidx (Rep.reidx q93 q94) q100) q103 :); have q109 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q92 (q94.run (q100.run (q103.run i)))) (@Transfer.Prog.models_empty q103.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q95
        (q100.run (q103.run i))) q109 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q95 q96 q100) q103) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q101
        (q103.run i)) q110 (@Rep.reidx _ _ _ x q101 q102 q103) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ q104 q111 q105 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) (modes z) _ v _ q104 q109 q105 :); have q115 := (Rep.reidx (@Rep.reidx _ q10 _ a.val q95 q96 q100) q103 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q95 (q100.run
        (q103.run i))) q114 q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q116 :); have q119 := (fun (q106 : ShelfModel.Sample → ℝ) (q107 : Rep q103.stage q25 q106) =>
        have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _ q106 q112 q107 :); have q118 := (@Transfer.Prog.fits q103.stage ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × Option ρ.1.1.2.K.V) × ℝ) (fun ρ => Mold ρ.1.1.1.1.2 ρ.1.2 ρ.1.1.1.2) (fun ρ => Kiln.glass ρ.1.1.2 ρ.1.2 (Test.exact (hurdle ρ.1.1.1.1.2 ρ.1.2 - DFunLike.coe (δ ρ.1.2) ρ.2) _root_.id))
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Option ρ.1.1.2.K.V) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) v) q25) (scenes v a)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q92 (q94.run (q100.run (q103.run i)))⟩, q95 (q100.run (q103.run i))⟩, q101 (q103.run i)⟩, q104 i⟩, q106 i⟩) q113 q117 :); (Transfer.doneBase q103.stage _ q118 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q103.stage Type ℝ) q119 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ z.f _ (Rep.reidx q93 q94) q100))) q121 :) :); (Transfer.discharge _ _ (batches a) _ _ q99 q123 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q91 _ _ _ _ (@Transfer.Prog.models_push q91
        (PUnit.{1}) _ _ _ z.f _ q92 (@Transfer.Prog.models_empty q91) q93)) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type 2) Frame) q126 :)
      have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q143 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
        (q6 : Rep q4.stage v q5) => have q141 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q12 :); have q140 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q7.run
        (q14.run i)))).C) (q8 (q14.run i))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run i)) q17 (@Rep.reidx _ q10 _ a.val q8 q9 q14) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q18 :); have q138 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Voice (q8 (q14.run (q20.run i)))) (q22 : Rep q20.stage r q21) =>
        have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run (q20.run i)))))
        (@Transfer.Prog.models_empty q20.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) q20 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5
        (q7.run (q14.run (q20.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q20.run i))) q29 (@Rep.reidx _ q10 _ a.val _
        (@Rep.reidx _ q10 _ a.val q8 q9 q14) q20) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) _ x _ (fun i => q15 (q20.run i)) q30 (@Rep.reidx _ _ _ x q15 q16 q20) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q21 q31 q22 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q27 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q4.run (q7.run (q14.run (q20.run i)))))) (@Transfer.Prog.models_empty q20.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Claim ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q33 _ (fun i => Alphabet.Claim (letters (q2 (q4.run (q7.run (q14.run (q20.run i)))))))
        (@Transfer.Prog.models_empty q20.stage) q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ (@Transfer.Prog.models_push _ _ _ q10 _ a.val _ _ q27 (@Rep.reidx _ q10 _ a.val _
        (@Rep.reidx _ q10 _ a.val q8 q9 q14) q20)) :); have q41 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q2 (q4.run (q7.run (q14.run (q20.run i)))))⟩) (fun i => port (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run
        (q20.run i)))) q36 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@seeAll._proof_1 z a) _ (@Transfer.Prog.models_push _ _ _ q10 _ a.val _ _ q27 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q14) q20)) :);
        have q43 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors (socket a)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets
        (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a)) (seeAll a) (fun i => ⟨⟨PUnit.unit, letters (q2 (q4.run (q7.run (q14.run (q20.run i)))))⟩, port (q2 (q4.run (q7.run
        (q14.run (q20.run i))))) (q8 (q14.run (q20.run i)))⟩) (fun i => eye (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run (q20.run i)))) q41 q42 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _
        (fun i => q8 (q14.run (q20.run i))) q27 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q14) q20) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i =>
        q15 (q20.run i)) q83 (Rep.reidx q16 q20) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q21 q84 q22 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q82) _ q85 :); have q136 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q20.stage q25 q23) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _ q23
        (@Transfer.Prog.models_empty q20.stage) q24 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q25) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-q25) _ (fun i =>
        -q23 i) q43 q45 :); have q87 := (@Transfer.Prog.models_push q20.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs (socket a))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors (socket a))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a)) (seeAll a)) (-q25)) (rod x r)
        (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2 (q4.run (q7.run (q14.run (q20.run i)))))⟩, port (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run (q20.run i)))⟩, eye (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run
        (q20.run i)))⟩, -q23 i⟩) (fun i => Kiln.rod (q15 (q20.run i)) (q21 i)) q46 q86 :); have q88 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q33 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) Transfer.Prog.empty q33) q34 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q4.run (q7.run (q14.run (q20.run i))))))⟩) (fun i =>
        { target := port (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run (q20.run i))), sensor := eye (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run (q20.run i))), offset := -q23 i, expr := Kiln.rod (q15 (q20.run i))
            (q21 i) }) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q87) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q33 q34) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim (letters ρ.1.1.1.1.2))) (HFinset q33) _ ({q34}) _ (fun i => {{ target := port (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run (q20.run i))), sensor := eye (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8
                                                                                         (q14.run (q20.run i))), offset := -q23 i, expr := Kiln.rod (q15 (q20.run i)) (q21 i) }}) q32 q89 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q128) _ (@Transfer.Prog.models_push _ _ _ _ _ q25 _ q23 (@Transfer.Prog.models_push _ _ _ _ _ v _ _ q84 q28) q24) :); have q130 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) × Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (fun ρ =>
        Mold ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2) (scenes v a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Finset
        (Alphabet.Claim (letters ρ.1.1.1.1.2))) (HFinset q33) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Input.Voices z a)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
        Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) a.val) x) r) {q34}) (after x v q25)
        (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q20.run i))))⟩, q5 (q7.run (q14.run (q20.run i)))⟩, q8 (q14.run (q20.run i))⟩, q15
        (q20.run i)⟩, q21 i⟩, {{ target := port (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run (q20.run i))), sensor := eye (q2 (q4.run (q7.run (q14.run (q20.run i))))) (q8 (q14.run
                                   (q20.run i))), offset := -q23 i, expr := Kiln.rod (q15 (q20.run i)) (q21 i) }}⟩) (fun i => Kiln.glass (q15 (q20.run i)) (q5 (q7.run (q14.run (q20.run i)))) (Test.exact (hurdle (q2 (q4.run (q7.run (q14.run
        (q20.run i))))) (q5 (q7.run (q14.run (q20.run i)))) - DFunLike.coe (δ (q5 (q7.run (q14.run (q20.run i))))) (q23 i)) _root_.id)) q90 q129 :); have q131 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ u, Ties
        (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u ∧ ρ.2 = Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u) _ _ q130 :); have q134 := (fun (q132 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q14.run (q20.run q132))))) (q5 (q7.run (q14.run
        (q20.run q132)))) (q8 (q14.run (q20.run q132))) (q15 (q20.run q132)) (q21 q132) (q23 q132) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q131 q134) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20.stage Type ℝ) q136 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q19 q138 :) :); (Transfer.discharge _ _ (batches a) _ _ q13 q140 :) :); (Transfer.discharge _ _ q10 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q141 :) :); (Transfer.discharge _ _ (modes z) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q145 :)
      exact Transfer.doneClose _ _ q147); clear x r depicts_lost v h; intro capture v capture x r capture)
  refine ⟨_,?_,rfl⟩
  rw [Kiln.hear_eye,map_neg,sub_eq_add_neg]
