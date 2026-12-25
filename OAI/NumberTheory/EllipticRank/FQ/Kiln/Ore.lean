-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Grade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

section

private theorem bundle_ext {g : Grid} {C : Catalog g} {a : Shape g} {ι : Type} [Fintype ι]
    (s t : ι → C.Key)
    (e : a.Iso ((SlotList.ofFamily s).bundle C))
    (f : a.Iso ((SlotList.ofFamily t).bundle C))
    (st : ∀ i, s i = t i)
    (h : ∀ u i, HEq (e u i) (f u i)) :
    (⟨_,e⟩ : Bundle C a) = ⟨_,f⟩ := by
  obtain rfl := funext st
  have : e = f := LinearEquiv.ext (fun u => funext fun i => eq_of_heq (h u i))
  rw [this]

variable (F : Frame) {a b : Shape F.g}

abbrev prim (x : Bundle F.C a) : Bundle F.C.tokens a :=
  ⟨x.l.map Catalog.Tok.seed,x.coords⟩

theorem prim_prod (x : Bundle F.C a) (y : Bundle F.C b) :
    prim F (x.prod y) = (prim F x).prod (prim F y) := by
  refine bundle_ext _ _ (prim F (x.prod y)).coords ((prim F x).prod (prim F y)).coords ?_ ?_
  · rintro (_|_) <;> rfl
  · rintro _ (_|_) <;> rfl

def offerTwo (x : Bundle F.C a) :
    Ctx.Reindex ((prim F x).ctx.prod (prim F x).ctx) (F.C.offer.ctx (x.ctx.prod x.ctx)) :=
  ⟨.refl _,.refl _,by rintro (_|_) <;> rfl, by rintro (_|_) _ <;> rfl⟩

theorem prim_ctx (x : Bundle F.C a) : (prim F x).ctx = F.C.offer.ctx x.ctx := rfl

theorem prim_project {x : Bundle F.C a} {y : Bundle F.C b} {f : a.Hom b}
    (h : Projects x y f) :
    (prim F x).ctx.Project (prim F y).ctx (liftHom f) := by
  obtain ⟨i,s,e⟩ := h
  let slot (k : F.C.Key) : F.C.tokens.Slot := .key (.seed k)
  refine ⟨i,fun j => congrArg slot (s j).symm,?_⟩
  have cell {k l} (h : k = l) (p : (F.C.shape k).Label) (q : (F.C.shape l).Label)
      (g : ∀ r, cast (congrArg (fun k => (F.C.shape k).Sig) h) (p r) = q r) :
      (⟨slot k,p⟩ : Sigma F.C.tokens.Sym) = ⟨slot l,q⟩ := by
    subst k; rw [show p = q from funext g]
  exact fun u j => (cell (s j) (fun r => x.coords (u r) (i j))
    (fun r => y.coords (f (u r)) j) (fun r => e (u r) j)).symm

end

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

/-- Primitive bundle considered as batch. -/
def stockpile (x : z.Ore a) : Batch a := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)
  (delta% (delta% ρ.1).2)) (fun ρ => prim (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z a)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (batches a) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                                (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                                have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                                have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
                                                have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                                (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle
                                                (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a)
                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x)
                                                (batches a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _
                                                (Input.Ore z a) _ _ q9 q18 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                (@Transfer.Prog.models_empty q1) q3)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :)
                                              exact Transfer.doneClose _ _ q24))

theorem stock_prod (x : z.Ore a) (y : z.Ore b) :
    stockpile (z.prodOre x y) = (stockpile x).pair (stockpile y) := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle capture.C capture_1) (y : Bundle capture.C capture_2), prim capture (Bundle.prod x y) = Bundle.prod (prim capture x) (prim capture y) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q8 := Input.shapes z
      let q36 := Input.Ore z (Input.pair z a b)
      let q37 := Input.prodOre z x y
      let q42 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
      let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q42 (Input.pair z a b).val
      have q50 := fun (q24 : ShelfModel.Stage) => have q48 := (fun (q25 : ShelfModel.Sample → Frame) (q26 : Rep q24 z.f q25) => have q46 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → Shape (q25 (q27.run i)).g)
        (q29 : Rep q27.stage (Input.pair z a b).val q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q31 :); have q45 := (fun
        (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Bundle (q25 (q27.run (q33.run i))).C (q28 (q33.run i))) (q35 : Rep q33.stage q37 q34) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q25
        (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q26 q27) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _ (fun i => q28 (q33.run i)) q38
        (@Rep.reidx _ q8 _ _ q28 q29 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q36 _ q37 _ q34 q39 q35 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q39 :); have q44 := (@Transfer.Prog.fits q33.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
        prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q36 q43 q37) (batches (Input.pair z a b)) (fun i => ⟨⟨⟨PUnit.unit, q25 (q27.run (q33.run i))⟩, q28
        (q33.run i)⟩, q34 i⟩) q40 q41 :); (Transfer.doneBase q33.stage _ q44 :) :); (Transfer.discharge _ _ q36 _ _ q32 q45 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24
        (PUnit.{1}) _ q4 _ z.f _ q25 (@Transfer.Prog.models_empty q24) q26)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Frame) q48 :)
      have q66 := @Batch.pair._proof_1 z a b (stockpile x) (stockpile y)
      let q77 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q42 a.val
      have q92 := fun (q67 : ShelfModel.Stage) => have q90 := (fun (q68 : ShelfModel.Sample → Frame) (q69 : Rep q67 z.f q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q68
        (@Transfer.Prog.models_empty q67) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q70 :); have q89 := (fun (q72 : Reidx q67) (q73 : (i : ShelfModel.Sample) → Shape (q68 (q72.run i)).g)
        (q74 : Rep q72.stage a.val q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q68 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q69 q72) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q73 q75 q74 :); have q78 := (@Transfer.Prog.rep_readType q72.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q77
        (fun i => ⟨⟨PUnit.unit, q68 (q72.run i)⟩, q73 i⟩) q76 :); have q87 := (fun (q79 : Reidx q72.stage) (q80 : (i : ShelfModel.Sample) → Bundle (q68 (q72.run (q79.run i))).C (q73 (q79.run i))) (q81 : Rep q79.stage x q80) =>
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q68 (q72.run (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q69 q72) q79) :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q73 (q79.run i)) q82 (@Rep.reidx _ q8 _ a.val q73 q74 q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q80 q83 q81 :);
        have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q83 :); have q86 := (@Transfer.Prog.fits q79.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ =>
        Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) q77 x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q68
        (q72.run (q79.run i))⟩, q73 (q79.run i)⟩, q80 i⟩) q84 q85 :); (Transfer.doneBase q79.stage _ q86 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q78 q87 :) :); (Transfer.discharge _ _ q8 _ _ q71 q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Frame) q90 :)
      let q94 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 q77 b.val
      have q120 := fun (q96 : ShelfModel.Stage) => have q118 := (fun (q97 : ShelfModel.Sample → Frame) (q98 : Rep q96 z.f q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q97
        (@Transfer.Prog.models_empty q96) q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q99 :); have q117 := (fun (q101 : Reidx q96) (q102 : (i : ShelfModel.Sample) → Shape (q97 (q101.run i)).g)
        (q103 : Rep q101.stage b.val q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q97 (q101.run i)) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q98 q101) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q102 q104 q103 :); have q106 := (@Transfer.Prog.rep_readType q101.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q42 b.val) (fun i => ⟨⟨PUnit.unit, q97 (q101.run i)⟩, q102 i⟩) q105 :); have q115 := (fun (q107 : Reidx q101.stage) (q108 : (i : ShelfModel.Sample) → Bundle
        (q97 (q101.run (q107.run i))).C (q102 (q107.run i))) (q109 : Rep q107.stage y q108) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q97 (q101.run (q107.run i)))
        (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q98 q101) q107) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q102 (q107.run i)) q110
        (@Rep.reidx _ q8 _ b.val q102 q103 q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q108 q111 q109 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q111 :); have q114 := (@Transfer.Prog.fits q107.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
        prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q42 b.val) y) (batches b)
        (fun i => ⟨⟨⟨PUnit.unit, q97 (q101.run (q107.run i))⟩, q102 (q107.run i)⟩, q108 i⟩) q112 q113 :); (Transfer.doneBase q107.stage _ q114 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q106 q115 :) :);
        (Transfer.discharge _ _ q8 _ _ q100 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 (Type 2) Frame) q118 :)
      have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q134 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
        (q7 : Rep q5.stage a.val q6) => have q132 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
        (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q13 :); have q130 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run
        (q9.run (q15.run i)))).C (q6 (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i))))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run i)) q18
        (@Rep.reidx _ q8 _ b.val q10 q11 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q19 :); have q128 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q9.run
        (q15.run (q21.run i))))).C (q10 (q15.run (q21.run i)))) (q23 : Rep q21.stage y q22) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q21 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q51 :); have q53 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q15) q21 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q21.run i)))) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10
        (q15.run (q21.run i))) q54 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q21) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q6 (q9.run (q15.run (q21.run i)))) (q10 (q15.run (q21.run i)))) q52 q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q21.run i)))) q52 q53 :); have q59 := (Rep.reidx (@Rep.reidx _ q8 _ b.val q10 q11 q15) q21 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q21.run i))) q58 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z a) _ x _
        (fun i => q16 (q21.run i)) q60 (Rep.reidx q17 q21) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ q22 q61 q23 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Input.prodOre._proof_2 z a b x y) _ q62 :); have q64 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q36 q43 q37 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run
        (q15.run (q21.run i))))⟩, Shape.prod (q6 (q9.run (q15.run (q21.run i)))) (q10 (q15.run (q21.run i)))⟩) (fun i => Bundle.prod (q16 (q21.run i)) (q22 i)) q57 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q50) _ q64 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ (@Transfer.Prog.models_push _ _ _ _ q77 x _ _ q58 (Rep.reidx q17 q21)) :);
        have q95 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) q94 (stockpile x) (fun i => ⟨⟨⟨PUnit.unit, q2
        (q5.run (q9.run (q15.run (q21.run i))))⟩, q6 (q9.run (q15.run (q21.run i)))⟩, q10 (q15.run (q21.run i))⟩) (fun i => prim (q2 (q5.run (q9.run (q15.run (q21.run i))))) (q16 (q21.run i))) q60 q93 :);
        have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ q22 (@Transfer.Prog.models_push _ _ _ q8 q42 b.val _ _ q52 q59) q23) :);
        have q122 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches b)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) q94 (stockpile x)) (stockpile y) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run
        (q15.run (q21.run i))))⟩, q6 (q9.run (q15.run (q21.run i)))⟩, q10 (q15.run (q21.run i))⟩, prim (q2 (q5.run (q9.run (q15.run (q21.run i))))) (q16 (q21.run i))⟩) (fun i => prim (q2 (q5.run (q9.run (q15.run (q21.run i)))))
        (q22 i)) q95 q121 :); have q123 := (Transfer.tr_eq _ _ (stockpile q37) (Batch.pair (stockpile x) (stockpile y)) _ _ q65 (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q122) :); have q126 := (fun (q124 : ShelfModel.Sample) => q0 (q2 (q5.run
        (q9.run (q15.run (q21.run q124))))) (q6 (q9.run (q15.run (q21.run q124)))) (q10 (q15.run (q21.run q124))) (q16 (q21.run q124)) (q22 q124) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q123 q126) :) :);
        (Transfer.discharge _ _ (Input.Ore z b) _ _ q20 q128 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q14 q130 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q132 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q136 :)
      exact Transfer.doneClose _ _ q138); clear x y; intro capture capture capture x y); exact prim_prod ..

variable {x : z.Ore a}

theorem stock_count : (stockpile x).count = z.countOre x := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle capture.C capture_1}, Eq (α := ℝ) (Nat.cast (SlotList.size (prim capture x).l)) (Nat.cast
                                                                  (SlotList.size x.l)) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   let q7 := Input.shapes z
                                                                   let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
                                                                   have q38 := fun (q14 : ShelfModel.Stage) => have q36 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q34 := (fun (q17 : Reidx q14)
                                                                     (q18 : (i : ShelfModel.Sample) → Shape (q15 (q17.run i)).g) (q19 : Rep q17.stage a.val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                     (fixed Frame) _ z.f _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Shape ρ.2.g) q7 _ a.val _ q18 q20 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q21 :); have q32 := (fun (q23 : Reidx q17.stage)
                                                                     (q24 : (i : ShelfModel.Sample) → Bundle (q15 (q17.run (q23.run i))).C (q18 (q23.run i))) (q25 : Rep q23.stage x q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Frame) (fixed Frame) _ z.f _ (fun i => q15 (q17.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q16 q17) q23) :);
                                                                     have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q18 (q23.run i)) q26 (@Rep.reidx _ q7 _ a.val q18 q19 q23) :);
                                                                     have q28 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                                                     (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q27 :); have q31 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ =>
                                                                     Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2)
                                                                     (Input.Ore z a) q30 x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q15 (q17.run (q23.run i))⟩, q18 (q23.run i)⟩, q24 i⟩) q28 q29 :); (Transfer.doneBase q23.stage _ q31 :) :);
                                                                     (Transfer.discharge _ _ (Input.Ore z a) _ _ q22 q32 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14
                                                                     (PUnit.{1}) _ _ _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q36 :)
                                                                   have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q53 := (fun (q4 : Reidx q1)
                                                                     (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                     (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q51 := (fun (q11 : Reidx q4.stage)
                                                                     (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                                                                     have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run i)) q39 (@Rep.reidx _ q7 _ a.val q5 q6 q11) :);
                                                                     have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q12 q40 q13 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (Transfer.doneClose _ _ q38) _ q41 :); have q43 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                                                                     (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q30 (stockpile x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) (fun i => prim (q2 (q4.run (q11.run i)))
                                                                     (q12 i)) q40 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.count._proof_1 z a (stockpile x)) _ q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@Input.countOre._proof_1 z a x) _ q41 :); have q46 := (Transfer.tr_eq _ _ (Batch.count (stockpile x)) (Input.countOre z x) _ _ q44 q45 :); have q49 := (fun
                                                                     (q47 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q47))) (q5 (q11.run q47)) (q12 q47) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q46 q49) :) :);
                                                                     (Transfer.discharge _ _ (Input.Ore z a) _ _ q10 q51 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                     (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q55 :)
                                                                   exact Transfer.doneClose _ _ q57); clear x stock_count; intro capture capture x); rfl

theorem stock_ready (h : z.Fine x) : (stockpile x).Ready := by
  refine Batch.ready _ (stock_count.symm ▸ h) ?_ ?_
  · have : (stockpile x).depth ≤ 0 := by
      (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {x : Bundle capture.C capture_1}, dmax capture (prim capture x).l ≤ 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := Input.shapes z
          let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
          have q38 := fun (q14 : ShelfModel.Stage) => have q36 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q34 := (fun (q17 : Reidx q14) (q18 : (i : ShelfModel.Sample) → Shape (q15 (q17.run i)).g)
            (q19 : Rep q17.stage a.val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q18 q20 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q21 :); have q32 := (fun (q23 : Reidx q17.stage)
            (q24 : (i : ShelfModel.Sample) → Bundle (q15 (q17.run (q23.run i))).C (q18 (q23.run i))) (q25 : Rep q23.stage x q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q17.run
            (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q16 q17) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q18 (q23.run i)) q26
            (@Rep.reidx _ q7 _ a.val q18 q19 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q27 :); have q31 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
            prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) q30 x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q15 (q17.run (q23.run i))⟩, q18
            (q23.run i)⟩, q24 i⟩) q28 q29 :); (Transfer.doneBase q23.stage _ q31 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q22 q32 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q14 _ _ _ _
            (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q36 :)
          have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
            have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q52 := (fun (q11 : Reidx q4.stage)
            (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
            (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run i)) q39
            (@Rep.reidx _ q7 _ a.val q5 q6 q11) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q12 q40 q13 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q38) _ q41 :); have q43 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q30 (stockpile x) (fun i =>
            ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) (fun i => prim (q2 (q4.run (q11.run i))) (q12 i)) q40 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.depth._proof_1 z a (stockpile x)) _ q43 :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Batch.depth (stockpile x)) _ (fun i => dmax (q2 (q4.run (q11.run i))) (prim (q2 (q4.run (q11.run i))) (q12 i)).l) (@Transfer.Prog.models_empty q11.stage) q44 :);
            have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q45 (@Transfer.tr_std q11.stage ℝ 0) :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q50 := (fun
            (q48 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q48))) (q5 (q11.run q48)) (q12 q48) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q10 q52 :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q54 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q56 :)
          exact Transfer.doneClose _ _ q58); clear x stock_ready h; intro capture capture x)
      exact (dmax_le ..).mpr ⟨le_rfl,fun _ => le_of_eq (Nat.cast_zero)⟩
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     have q6 := Tropic.Step.sign_zero q5 (Batch.depth (stockpile x)) (@Batch.depth_nn z a (stockpile x)) this
     have q7 := fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) (Batch.depth (stockpile x)) z.A) => Tropic.Step.cmp_z _ _ _ _ q3 q6
     have q8 := fun (q1 : ¬Grow 2 (Batch.depth (stockpile x)) z.A) => q1 (Classical.byContradiction q7)
     exact Classical.byContradiction q8)
  · (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) {x : Bundle F.C capture}, SlotList.All (prim F x).l (Catalog.Tok.Fits F.s.M) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := Input.shapes z
        let q32 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
        have q40 := fun (q16 : ShelfModel.Stage) => have q38 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) => have q36 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Shape (q17 (q19.run i)).g)
          (q21 : Rep q19.stage a.val q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q18 q19) :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q23 :); have q34 := (fun (q25 : Reidx q19.stage)
          (q26 : (i : ShelfModel.Sample) → Bundle (q17 (q19.run (q25.run i))).C (q20 (q25.run i))) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q17 (q19.run
          (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q18 q19) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q20 (q25.run i)) q28
          (@Rep.reidx _ q9 _ a.val q20 q21 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q26 q29 q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q29 :); have q33 := (@Transfer.Prog.fits q25.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
          prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) q32 x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q17 (q19.run (q25.run i))⟩, q20
          (q25.run i)⟩, q26 i⟩) q30 q31 :); (Transfer.doneBase q25.stage _ q33 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q24 q34 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _
          (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ z.f _ q17 (@Transfer.Prog.models_empty q16) q18)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q38 :)
        have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q55 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q53 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q11 :); have q51 := (fun (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q13.run i)))).C (q7 (q13.run i))) (q15 : Rep q13.stage x q14) =>
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q13) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q13.run i)) q41 (@Rep.reidx _ q9 _ a.val q7 q8 q13) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2)
          (Input.Ore z a) _ x _ q14 q42 q15 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q43 :); have q45 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q32 (stockpile x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q13.run i)))⟩, q7 (q13.run i)⟩) (fun i => prim (q2 (q4.run (q6.run (q13.run i)))) (q14 i)) q42 q44 :);
          have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.l (Catalog.Tok.Fits ρ.1.1.2.s.M)) _ _ q45 :); have q49 := (fun (q47 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run (q13.run q47)))) (q7 (q13.run q47))
          (q14 q47) :); have q50 := (Transfer.finish (Batch.Fits (stockpile x)) _ q46 q49 :); (Transfer.doneBase q13.stage _ q50 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q12 q51 :) :); (Transfer.discharge _ _ q9 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q53 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q57 :)
        exact Transfer.doneClose _ _ q59); clear x stock_ready h; intro F capture x); exact fun _ => F.vol_le _

theorem stock_fine (h : (stockpile x).Ready) : z.Fine x := by
  rw [Input.Fine, ← stock_count]; exact h.count

theorem stock_reads (ω : Oracle.Eye) (h : z.Fine x) :
    Reads z ω (iconst _ (z.normOre x)) ((stockpile x).rate ω) := by
  refine ((stock_ready h).rate_reads ω).pull (Oracle.bounded_const _) on_true ?_
  intro w _
  have : |(stockpile x).stage.rateRead w - z.normOre x| ≤ z.countOre x * z.M⁻¹ := by
    (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ {x10 : Bundle F.C capture}, ∀ (x11 : Oracle.World), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w => ∑ i, Db.rate (F.reader.table w) ((Bundle.ctx
       (prim F x10)).slot i)) x11 - Frame.normOre F x10)) (Nat.cast (SlotList.size x10.l) * (Nat.cast F.s.M)⁻¹) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q20 := fixed ℝ
        let q21 := Stage.rateRead (Batch.stage (stockpile x))
        let q22 := ieval q21 w
        let q23 := q22 - Input.normOre z x
        have q28 := fun (q17 : ShelfModel.Stage) => have q26 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17 q23 q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q23 _ q18 (@Transfer.Prog.models_empty q17) q19 :);
          have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q20 _ q24 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q26 :)
        have q29 := @instSubHy._proof_1 ℝ Real.instSub q22 (Input.normOre z x)
        have q30 := @Stage.rateRead._proof_1 z (Batch.stage (stockpile x))
        have q55 := fun (q32 : ShelfModel.Stage) => have q53 := (fun (q33 : ShelfModel.Sample → Frame) (q34 : Rep q32 z.f q33) => have q51 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → Shape (q33 (q35.run i)).g)
          (q37 : Rep q35.stage a.val q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q33 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q34 q35) :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q36 q38 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q39 :); have q49 := (fun
          (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → Bundle (q33 (q35.run (q41.run i))).C (q36 (q41.run i))) (q43 : Rep q41.stage x q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
          (fun i => q33 (q35.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q34 q35) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q36
          (q41.run i)) q44 (@Rep.reidx _ _ _ a.val q36 q37 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q42 q45 q43 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q45 :); have q48 := (@Transfer.Prog.fits q41.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
          prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q33 (q35.run (q41.run i))⟩, q36 (q41.run i)⟩, q42 i⟩) q46 q47 :);
          (Transfer.doneBase q41.stage _ q48 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q40 q49 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32
          (PUnit.{1}) _ _ _ z.f _ q33 (@Transfer.Prog.models_empty q32) q34)) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Frame) q53 :)
        have q74 := @instMulHy._proof_1 ℝ Real.instMul (Input.countOre z x) ((Input.M z)⁻¹)
        have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q93 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q91 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :); have q89 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q12.run i)))).C (q7 (q12.run i)))
          (q14 : Rep q12.stage x q13) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q6) q12) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q13 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q31
          (@Rep.reidx _ _ _ a.val q7 q8 q12)) q14) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run i)) q31 (@Rep.reidx _ _ _ a.val q7 q8 q12) :);
          have q58 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
          (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (stockpile x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run i)))⟩, q7 (q12.run i)⟩) (fun i => prim (q2 (q4.run
          (q6.run (q12.run i)))) (q13 i)) q57 q56 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.stage._proof_1 z a (stockpile x)) _ q58 :); have q60 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Batch.stage (stockpile x)) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run i)))⟩)
          (fun i => Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run i)))) (q13 i))) q31 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
          (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Oracle.World) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ) q61
          (@Transfer.tr_std q12.stage Type ℝ) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q60 :); have q64 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (NSA.Arr Oracle.Worlds q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q20) q21
          (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q12.run i)))).reader.table w) ((Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run i)))) (q13 i))).slot i_1)) q62 q63 :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.normOre._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q13 q57 q14) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.countOre._proof_1 z a x) _
          (@Transfer.Prog.models_push _ _ _ _ _ x _ q13 q57 q14) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (Input.countOre z x) _ (fun i => Nat.cast (SlotList.size (q13 i).l))
          (@Transfer.Prog.models_empty q12.stage) q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q31 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run
          (q6.run (q12.run i)))).s.M) (@Transfer.Prog.models_empty q12.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q78 :); have q80 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q20 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q6.run (q12.run i)))).s.M)⁻¹) q76 q79 :); have q87 := (fun (q15 : ShelfModel.Sample → Oracle.World) (q16 : Rep q12.stage w q15) =>
          have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ q15 q64 q16 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q20 q21 w) _ q65 :);
          have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q22 _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q12.run i)))).reader.table (q15 i)) ((Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run i)))) (q13 i))).slot i_1))
          (@Transfer.Prog.models_empty q12.stage) q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (Input.normOre z x) _ (fun i => Frame.normOre (q2 (q4.run (q6.run (q12.run i)))) (q13 i)) q67 q68 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q23 _ (fun i => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q12.run i)))).reader.table (q15 i)) ((Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run i))))
          (q13 i))).slot i_1) - Frame.normOre (q2 (q4.run (q6.run (q12.run i)))) (q13 i)) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q69) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q28) _ q70 :); have q72 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (|q23|) _ (fun i => |∑ i_1, Db.rate ((q2 (q4.run
          (q6.run (q12.run i)))).reader.table (q15 i)) ((Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run i)))) (q13 i))).slot i_1) - Frame.normOre (q2 (q4.run (q6.run (q12.run i)))) (q13 i)|) (@Transfer.Prog.models_empty q12.stage) q72 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (Input.countOre z x * (Input.M z)⁻¹) _ (fun i => Nat.cast (SlotList.size (q13 i).l) * (Nat.cast (q2 (q4.run (q6.run (q12.run i)))).s.M)⁻¹) q73
          (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q80) :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q81 :); have q85 := (fun (q83 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run (q12.run q83)))) (q7 (q12.run q83))
          (q13 q83) (q15 q83) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q82 q85) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Oracle.World) q87 :) :); (Transfer.discharge _ _
          (Input.Ore z a) _ _ q11 q89 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q91 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q95 :)
        exact Transfer.doneClose _ _ q97); clear x stock_reads h w; intro F capture x w)
    change |(∑ i, (F.reader.table w).rate (F.C.offer.slot (.key (x.l.slot i)))) -
        ∑ i, F.rate (.key (x.l.slot i))| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum fun _ _ => (F.reader.blanket w).fresh _).trans_eq ?_)
    simp [SlotList.size]
  rw [iconst_apply]; (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Scale.v z.G
                      let q3 := ieval (Stage.rateRead (Batch.stage (stockpile x))) w
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Input.Gbig z
                      let q7 := Tropic.Step.one q5
                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q6 q7) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                      have q11 := fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                      let q13 := Input.normOre z x - q3
                      let q15 := Input.countOre z x
                      let q16 := q15 * (Input.M z)⁻¹
                      let q17 := q3 - Input.normOre z x
                      let q18 := |q17|
                      let q19 := Tropic.Op.sub q5 q18 q17
                      let q20 := Tropic.Op.sub q5 q18 (Tropic.Op.neg q5 q17)
                      let q21 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q13) fun h => q15)) (Tropic.fork q5 5
                                                         (Tropic.fork q5 4 (fun h => Input.M z) fun h => (Input.M z)⁻¹) (Tropic.fork q5 6 (fun h => q16) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h =>
                        Tropic.Op.neg q5 q17) fun h => q17) (Tropic.fork q5 10 (fun h => Tropic.Step.zero q5) fun h => q18)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q20) fun h => Tropic.Op.sub q5 q18 q16) (Tropic.fork q5 14
                        (fun h => q3) (Tropic.fork q5 15 (fun h => Input.normOre z x) fun h => Tropic.Op.sub q5 q6 (Input.M z))))) }
                      have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 8 _ 27 rfl rfl) q17 _ (@Tropic.spot_intro q5 q21 9 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 10 _ 27 rfl rfl)
                        (@Tropic.Op.negRow q5 q17)) _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q19 _ (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) q17 _ (@Tropic.spot_intro q5 q21 9 q17 27 rfl rfl) q18 _
                        (@Tropic.spot_intro q5 q21 11 q18 27 rfl rfl) (@Tropic.Op.subRow q5 q18 q17)))
                      have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q20 _ (@Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 8 _ 27 rfl rfl) q18 _
                        (@Tropic.spot_intro q5 q21 11 q18 27 rfl rfl) (@Tropic.Op.subRow q5 q18 _))) _ (@Tropic.Lin.rzTimes q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 13 _ 27 rfl rfl) q16 _
                        (@Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) q18 _ (@Tropic.spot_intro q5 q21 11 q18 27 rfl rfl) (@Tropic.Op.subRow q5 q18 q16)) 2)
                      have q28 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
                      have q29 := Tropic.spot_intro q5 q21 10 (Tropic.Step.zero q5) 27 rfl rfl
                      have q30 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                      have q31 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ q29 (Tropic.Step.of_zero _ _ false q30)
                      have q32 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 27 10)) q31
                      have q33 := Tropic.Lin.ofGood _ _ true q19 false _ _ (Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) (@Tropic.Op.maxY q5 q17 _)
                      have q36 := Tropic.spot_intro q5 q21 13 (Tropic.Op.sub q5 q18 q16) 27 rfl rfl
                      have q37 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q18 q16)) (Tropic.Op.leSub q5 q18 q16) this
                      have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q36 q37) 2
                      let q42 := Tropic.Step.two q5
                      have q43 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q13 _ (Tropic.spot_intro q5 q21 2 q13 27 rfl rfl) q3 _ (@Tropic.spot_intro q5 q21 14 q3 27 rfl rfl) _ _
                        (@Tropic.spot_intro q5 q21 15 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ q3))) 2
                      have q44 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (@Tropic.spot_intro q5 q21 9 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 15 _ 27 rfl rfl) q3 _
                        (@Tropic.spot_intro q5 q21 14 q3 27 rfl rfl) (@Tropic.Op.subRow q5 q3 _))) 2
                      have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 9 q17 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 11 q18 27 rfl rfl) (Tropic.Op.subRow q5 q18 q17)
                      have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q20 _ (Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 8 _ 27 rfl rfl) q18 _
                        (Tropic.spot_intro q5 q21 11 q18 27 rfl rfl) (@Tropic.Op.subRow q5 q18 _)))
                      have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 8 _ 27 rfl rfl) q17 _ (@Tropic.spot_intro q5 q21 9 q17 27 rfl rfl) _ _ q29 (@Tropic.Op.negRow q5 q17)) _ q46
                      have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44) _ q47
                      have q49 := Tropic.Lin.ofGood _ _ false q13 false _ _ q29 rfl
                      have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q48) (Tropic.Pack.spot (Nat.pow 27 10)) q49
                      have q55 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) (@Tropic.Op.maxX q5 q17 _)
                      have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (@Tropic.Lin.ofGood q5 q21 _ q20 _ _ _ q36 q37) 2
                      have q60 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ q29 (Tropic.Step.of_zero _ _ false q30)
                      have q61 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q20 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)) (Tropic.Pack.spot (Nat.pow 27 10)) q60
                      have q73 := Tropic.spot_intro q5 q21 4 (Input.M z) 27 rfl rfl
                      have q74 := Tropic.spot_intro q5 q21 5 ((Input.M z)⁻¹) 27 rfl rfl
                      have q76 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (Input.M z))) (Tropic.Op.leSub q5 q6 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                      have q77 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q21 16 _ 27 rfl rfl) q76
                      have q82 := fun (q80 : Tropic.Good q5 true true q6) => have q81 := (Tropic.Step.sign_zero q5 q6 (@And.left _ _ (@Input.g_size z)) q80 :); (Tropic.Step.cmp_z _ _ _ _ q8 q81 :)
                      have q84 := fun (q75 : ¬Tropic.Promo q5 true q6 (Input.M z)) => have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q73 q75) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 27 16))) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q6 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 16 _ 27 rfl rfl) _ _ q73 q6 _
                        (Tropic.spot_intro q5 q21 1 q6 27 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q78 :); (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q5 q21 1 q6 27 rfl rfl) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 27 16))))) q79 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q82 :)
                      have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                      have q86 := Tropic.Step.cmp_link _ q42 _ _ q85 (Tropic.Step.cmp_z _ _ _ _ q8)
                      have q87 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q73 _ _ q74 rfl q86)
                      have q88 := Tropic.Mag.ofUnit _ _ q2 _ q87
                      have q90 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q5 q21 1 q6 27 rfl rfl) _ _ q73 q85 (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q2)
                      have q112 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))))) 27 rfl rfl
                      have q114 := fun (q1 : ¬AlmostEq q2 (Input.normOre z x) q3) => have q14 := (fun (q12 : ¬Tropic.Cmp q5 q2 q7 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q5 q21 0 q7 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q13 27 rfl rfl) (Classical.byContradiction q14) q11 (Tropic.Mag.rootMark q5 q2) :); have q23 := (Tropic.Mag.plus _ _ _ _
                        (@Tropic.Mag.ofUnit q5 _ q2 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 27 rfl rfl))) _ q22 :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q11 :); have q94 := (fun
                        (q52 : Tropic.Cmp q5 q42 q13 q20) => have q65 := (fun (q62 : Tropic.Good q5 true true q20) => have q64 := (Tropic.Step.sign_zero _ q20 (@Tropic.Op.maxY q5 q17 _) q62 :);
                        (Tropic.Step.cmp_link _ _ _ _ q52 q63 q64 :) :); have q67 := (fun (q54 : ¬Tropic.Promo q5 true q20 q16) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) q54 :);
                        have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q56 2 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) q55 _
                        (Tropic.Lin.plus _ _ _ _ _ q57 _ q58) :); (Tropic.Lin.finish q5 q21 true q20 true (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
                        (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q59) 0
                        (@Tropic.checked q5 q21 _ 27 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q71 := (fun (q53 : Tropic.Good q5 false false q15) =>
                        have q69 := (Tropic.Step.prod_left q5 q15 ((Input.M z)⁻¹) q16 rfl q53 :); (Tropic.Step.cmp_link _ q42 _ _ q68 (Tropic.Step.cmp_link _ _ _ _ q52 q63) q69 :) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q5 q21 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q7 27 rfl rfl) h q71 (Tropic.Mag.rootMark q5 q2) :); have q89 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q72 _ q88) :);
                        have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 q2 _ (@Tropic.Mag.ofMul q5 q21 q15 _ (Tropic.spot_intro q5 q21 3 q15 27 rfl rfl) _ _ q74 q16 _ (Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) rfl
                        (@Tropic.Step.cmp_link q5 q42 q20 q16 q68 (Tropic.Step.cmp_link _ _ _ _ q52 q63)))) _ q90 :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q5 q21 q2 _ (@Tropic.Mag.weak q5 q21 q2 q42 q13 _
                        (Tropic.spot_intro q5 q21 2 q13 27 rfl rfl) q20 _ (Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) q52 q63 (Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q21 q2 q42 q20 _
                        (Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) q68 (Tropic.Step.cmp_link _ _ _ _ q52 q63) (Tropic.Mag.twoMark q5 q2))) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q5 q21 0 q7 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 27 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q89 _ q92) (@Tropic.checked q5 q21 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
                        have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 12 q20 27 rfl rfl) q94 :); have q98 := (fun (q41 : ¬Tropic.Cmp q5 q42 q13 q19) => have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                        (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) q41 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q51 (Tropic.Pack.spot (Nat.pow 27 12)) q95 :);
                        (Tropic.Lin.finish q5 q21 false q13 true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q21 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) 2) (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) 2)) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                        (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                        (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q96) 1 (@Tropic.checked q5 q21 _ 27 rfl rfl) q63 :) :); have q101 := (fun (q40 : Tropic.Good q5 true true q19) =>
                        have q99 := (Tropic.Step.sign_zero _ q19 (@Tropic.Op.maxX q5 q17 _) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q63 q99 :) :); have q103 := (fun (q25 : ¬Tropic.Promo q5 true q19 q16) =>
                        have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) q25 :); have q35 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q34 2 :);
                        have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q33 _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) :); (Tropic.Lin.finish q5 q21 true q19 true (Tropic.Pack.spot (Nat.pow 27 7))
                        (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
                        (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 27 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2)))
                        (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) 2) (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) 0 (@Tropic.checked q5 q21 _ 27 rfl rfl) q101 :) :); have q104 := (Tropic.Step.promo_cmp _ _ _ _
                        (Classical.byContradiction q103) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) q63 :); have q107 := (fun (q24 : Tropic.Good q5 false false q15) =>
                        have q106 := (Tropic.Step.prod_left q5 q15 ((Input.M z)⁻¹) q16 rfl q24 :); (Tropic.Step.cmp_link _ q42 _ _ q104 q105 q106 :) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q5 q21 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q7 27 rfl rfl) h q107 (Tropic.Mag.rootMark q5 q2) :); have q109 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q108 _ q88) :);
                        have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 q2 _ (@Tropic.Mag.ofMul q5 q21 q15 _ (Tropic.spot_intro q5 q21 3 q15 27 rfl rfl) _ _ q74 q16 _ (Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) rfl
                        (@Tropic.Step.cmp_link q5 q42 q19 q16 q104 q105))) _ q90 :); have q111 := (Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.plus q5 q21 q2 _ (@Tropic.Mag.weak q5 q21 q2 q42 q13 _
                        (Tropic.spot_intro q5 q21 2 q13 27 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) (Classical.byContradiction q98) q63 (Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q21 q2 q42 q19 _
                        (Tropic.spot_intro q5 q21 7 q19 27 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 6 q16 27 rfl rfl) q104 q105 (Tropic.Mag.twoMark q5 q2))) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q5 q21 0 q7 27 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 27 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q109 _ q111) q112 :); (Tropic.Mag.finish _ _ q113 :)
                      exact Classical.byContradiction q114)

theorem stock_rate (ω : Oracle.Eye) (h : z.Fine x) :
    z.normOre x =ₐ[z.G.v] ((stockpile x).rate ω).val := by
  simpa using (stock_reads ω h).approx

theorem stock_joint (ω : Oracle.Eye) (h : z.Fine x) (r : z.Voices a) :
    Reads z ω (z.joint x r) (((stockpile x).duet r).h ω) := by
  rw [show z.joint x r = ((stockpile x).duet r).one.reader from ?_]
  · exact (Scan.recOne ω _ (Stage.Sound.prod (stock_ready h) (stock_ready h))).reads
  · (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ {x9 : Bundle F.C capture}, ∀ (x10 : Voice capture), @Eq (Oracle.World → ℝ) (Frame.joint F x9 x10) (fun (w : Oracle.World) => @Db.fare (Catalog.Slot (Catalog.tokens F.C))
       (Catalog.Sym (Catalog.tokens F.C)) (Ctx.prod (Bundle.ctx (prim F x9)) (Bundle.ctx (prim F x9))) F.K (F.reader.table w) none (@Tape.tap (Catalog.Slot (Catalog.tokens F.C)) (Catalog.Sym (Catalog.tokens F.C)) (Clock.ports F.K none)
       (Ctx.prod (Bundle.ctx (prim F x9)) (Bundle.ctx (prim F x9))) 1 (@Shot.Dest ((Ctx.prod (Bundle.ctx (prim F x9)) (Bundle.ctx (prim F x9))).Ω) ({ Dest := x10.Band, fn := fun u => x10.code u.1 - x10.code u.2 })) (@Shot.fn ((Ctx.prod
       (Bundle.ctx (prim F x9)) (Bundle.ctx (prim F x9))).Ω) ({ Dest := x10.Band, fn := fun u => x10.code u.1 - x10.code u.2 })))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q27 := stockpile x
        let q28 := Batch.stage q27
        let q29 := Stage.prod q28 q28
        let q30 := Scan.one (Batch.duet q27 r)
        have q54 := fun (q31 : ShelfModel.Stage) => have q52 := (fun (q32 : ShelfModel.Sample → Frame) (q33 : Rep q31 z.f q32) => have q50 := (fun (q34 : Reidx q31) (q35 : (i : ShelfModel.Sample) → Shape (q32 (q34.run i)).g)
          (q36 : Rep q34.stage a.val q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q32 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q33 q34) :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q38 :); have q48 := (fun
          (q40 : Reidx q34.stage) (q41 : (i : ShelfModel.Sample) → Bundle (q32 (q34.run (q40.run i))).C (q35 (q40.run i))) (q42 : Rep q40.stage x q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
          (fun i => q32 (q34.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q33 q34) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q35
          (q40.run i)) q43 (@Rep.reidx _ _ _ a.val q35 q36 q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q41 q44 q42 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q44 :); have q47 := (@Transfer.Prog.fits q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
          prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q32 (q34.run (q40.run i))⟩, q35 (q40.run i)⟩, q41 i⟩) q45 q46 :);
          (Transfer.doneBase q40.stage _ q47 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q39 q48 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q31 _ _ _ _ (@Transfer.Prog.models_push q31
          (PUnit.{1}) _ _ _ z.f _ q32 (@Transfer.Prog.models_empty q31) q33)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Frame) q52 :)
        have q64 := @Scan.tap._proof_1 z q29 (Batch.duet q27 r) (cold z) 1
        have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q83 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q81 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :); have q79 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q12.run i)))).C (q7 (q12.run i)))
          (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q6) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run i)) q15 (@Rep.reidx _ _ _ a.val q7 q8 q12) :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q16 :); have q77 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Voice (q7 (q12.run (q18.run i)))) (q20 : Rep q18.stage r q19) =>
          have q21 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q18.run i)))))
          (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx
          (@Rep.reidx _ _ _ a.val q7 q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ (fun i => q13 (q18.run i)) q23 (Rep.reidx q14 q18) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ q19 q24 q20 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.joint._proof_1 z a x r) _ q25 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q24 :); have q56 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) q27 (fun i => ⟨⟨PUnit.unit, q2 (q4.run
          (q6.run (q12.run (q18.run i))))⟩, q7 (q12.run (q18.run i))⟩) (fun i => prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))) q23 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Batch.stage._proof_1 z a q27) _ q56 :); have q58 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) q28 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩) (fun i => Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) q22 q57 :);
          have q59 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q28) q28 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run
          (q12.run (q18.run i))))⟩, Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))⟩) (fun i => Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) q58 q57 :);
          have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z q28 q28) _ q59 :); have q61 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q29 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩) (fun i => Ctx.prod (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run
          (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))))) q22 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q22 :);
          have q63 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q29) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩, Ctx.prod
          (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))))⟩) (fun i => none) q61 q62 :);
          have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.duet._proof_1 z a q27 r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ q19 q56 q20) :); have q66 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩) (fun i => none) q22 q62 :);
          have q67 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q29 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩, none⟩) (fun i => Ctx.prod
          (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))))) q66 q60 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q67 (@Transfer.tr_std q18.stage ℝ 1) :); have q69 := (@Transfer.Prog.models_push q18.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q29) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q29) 1) (Batch.duet q27 r) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩, none⟩, Ctx.prod (Bundle.ctx (prim
          (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))))⟩, 1⟩) (fun i =>
          { Dest := (q19 i).Band, fn := fun u => (q19 i).code u.1 - (q19 i).code u.2 }) q68 q65 :); have q70 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q29 (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ =>
          Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q29)
          (cold z)) q30 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q18.run i))))⟩, Ctx.prod (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run
          (q18.run i))))) (q13 (q18.run i))))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q18.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run
          (q6.run (q12.run (q18.run i))))).C)) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))))) (OfNat.ofNat (nat_lit 1))
          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q18.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q18.run i))))).C)) (Bundle.ctx (prim (q2
          (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13
          (q18.run i)))))) { Dest := (q19 i).Band, fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q18.run i))))).C)) (Ctx.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run
                               (q18.run i))))).C)) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))))) =>
                               (q19 i).code u.1 - (q19 i).code u.2 }) (Shot.fn { Dest := (q19 i).Band, fn := fun (u : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q18.run i))))).C)) (Ctx.prod (α := Catalog.Sym
                                                                                   (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q18.run i))))).C)) (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i))))
                                                                                   (Bundle.ctx (prim (q2 (q4.run (q6.run (q12.run (q18.run i))))) (q13 (q18.run i)))))) => (q19 i).code u.1 - (q19 i).code u.2 })) q63
          (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q69) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q29 (cold z) q30) _ q70 :); have q72 := (Transfer.tr_eq _ _ (Input.joint z x r)
          (Reel.reader q30) _ _ q26 q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run (q12.run (q18.run q73))))) (q7 (q12.run (q18.run q73))) (q13 (q18.run q73)) (q19 q73) :); (Transfer.doneBase q18.stage _
          (Transfer.finish _ _ q72 q75) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q17 q77 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q11 q79 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q81 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q85 :)
        exact Transfer.doneClose _ _ q87); clear x stock_joint h r; intro F capture x r); funext w
    exact ((Block.Same.tap (offerTwo F x) 1 (fun u => r.code u.1 - r.code u.2)
      (fun u => r.code u.1 - r.code u.2) (fun _ _ => Iff.rfl)).cost (v:=none)
        (F.reader.blanket w).toInvariant).symm

theorem stock_clear {r : z.Voices a} : z.Clear x r ↔ (stockpile x).Clear r := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨stock_ready h, fun ω => by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := Scan.h ω (Batch.duet (stockpile x) r)
                                       let q3 := Batch.rate (stockpile x) ω
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Scale.R.val q2
                                       let q8 := Scale.R.val q3
                                       let q9 := Tropic.Op.sub q6 q7 q8
                                       let q10 := ω.eval (Input.joint z x r)
                                       let q11 := q10 - q7
                                       let q12 := Tropic.Step.one q6
                                       let q13 := q10 - Input.normOre z x
                                       let q14 := max q13 0
                                       let q15 := Input.normOre z x - q8
                                       let q16 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q12) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => q8)
                                                                          fun h => q7))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q13) (Tropic.fork q6 6 (fun h => Input.normOre z x) fun h => q10)) (Tropic.fork q6 8 (fun h =>
                                         Tropic.Op.sub q6 q14 q13) (Tropic.fork q6 9 (fun h => q14) fun h => q15))) }
                                       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 2 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q7 21 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
                                       have q18 := Tropic.spot_intro q6 q16 6 (Input.normOre z x) 21 rfl rfl
                                       have q19 := Tropic.Lin.radd q6 q16 q13 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q6 q16 5 q13 21 rfl rfl) (Input.normOre z x) (Tropic.Pack.spot (Nat.pow 21 6)) q18 q10 (Tropic.Pack.spot
                                         (Nat.pow 21 7)) (Tropic.spot_intro q6 q16 7 q10 21 rfl rfl) (Tropic.Op.subRow q6 q10 (Input.normOre z x))
                                       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
                                       have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 10 q15 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q8 21 rfl rfl) _ _ q18 (Tropic.Op.subRow q6 (Input.normOre z x) q8)
                                       have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q11 _ (@Tropic.spot_intro q6 q16 0 q11 21 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 4 q7 21 rfl rfl) q10 _
                                         (Tropic.spot_intro q6 q16 7 q10 21 rfl rfl) (@Tropic.Op.subRow q6 q10 q7)))
                                       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 8 _ 21 rfl rfl) q13 _ (Tropic.spot_intro q6 q16 5 q13 21 rfl rfl) q14 _
                                         (@Tropic.spot_intro q6 q16 9 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q13))) _ q22
                                       have q24 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
                                       let q26 := Scale.v z.G
                                       have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q12 q14) (@Iff.refl _) (k ω)
                                       let q31 := Tropic.Step.two q6
                                       have q41 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q12 q11) (@Iff.refl _) (Reads.approx (stock_joint ω h r))
                                       have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q12 q15) (@Iff.refl _) (stock_rate ω h)
                                       have q52 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 2)))))) 21 rfl rfl
                                       have q58 := Tropic.spot_intro q6 q16 8 (Tropic.Op.sub q6 q14 q13) 21 rfl rfl
                                       have q59 := Tropic.Lin.ofGood _ _ true q9 false _ _ q58 (Tropic.Op.maxX q6 q13 (Tropic.Step.zero q6))
                                       have q68 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 2)))))) 21 rfl rfl
                                       have q70 := fun (q1 : ¬q2 ≤ q3) => have q30 := (fun (q28 : Tropic.Good q6 false false q9) => have q29 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8)
                                         (Tropic.Step.of_zero _ _ true q28) :); (q1 (Iff.mpr (@RTrop.le z.G q2 q3) q29) :) :); have q37 := (fun (q34 : q7 = q8) => have q35 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                         (@Tropic.Op.eqSub q6 q7 q8) q34) :); have q36 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) q35 :); (q1 (Iff.mpr (@RTrop.le z.G q2 q3) q36) :) :);
                                         have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q2 q3) (Iff.mpr (@Iff.refl _) q37) :); have q40 := (fun (q33 : ¬Tropic.Cmp q6 q26 q12 q9) => @Iff.mp _ (¬¬Grow q26 1 (q7 - q8)) (@Iff.refl _) q38
                                         (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q9 21 rfl rfl)
                                         (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.rootMark q6 q26) :); have q45 := (fun (q25 : Tropic.Promo q6 true q9 q14) => have q32 := (Tropic.Step.cmp_link _ q31 _ _
                                         (Tropic.Step.promo_cmp _ _ _ _ q25) q30 :); have q43 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 2 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 9 q14 21 rfl rfl)
                                         (Tropic.Step.promo_cmp _ _ _ _ q25) q30 (Tropic.Mag.twoMark q6 q26) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 9 q14 21 rfl rfl) _ _
                                         (Tropic.spot_intro q6 q16 1 q12 21 rfl rfl) q27 q32 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) (@Tropic.checked q6 q16 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :);
                                         have q46 := (Tropic.Lin.ofNotPromo q6 q16 q9 true q14 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q6 q16 9 q14 21 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q24
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q46 :); have q54 := (fun (q48 : Tropic.Promo q6 true q9 q15) => have q49 := (Tropic.Step.cmp_link _ q31 _ _
                                         (Tropic.Step.promo_cmp _ _ _ _ q48) q30 :); have q51 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 2 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 q15 21 rfl rfl)
                                         (Tropic.Step.promo_cmp _ _ _ _ q48) q30 (Tropic.Mag.twoMark q6 q26) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q15 21 rfl rfl) _ _
                                         (Tropic.spot_intro q6 q16 1 q12 21 rfl rfl) q50 q49 _ (Tropic.Mag.plus _ _ _ _ q42 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofNotPromo q6 q16 q9 true q15
                                         (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q6 q16 10 q15 21 rfl rfl) q54 :); have q63 := (fun (q61 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le z.G q2 q3) (@Iff.mpr _ _
                                         (Tropic.Op.leSub q6 q7 q8) q61)) :); have q65 := (fun (q4 : ¬Tropic.Promo q6 false q9 q11) => have q56 := (Tropic.Lin.ofNotPromo q6 q16 q9 false q11 (Tropic.Pack.spot (Nat.pow 21 0))
                                         (Tropic.spot_intro q6 q16 0 q11 21 rfl rfl) q4 :); have q57 := (Tropic.Lin.plus q6 q16 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q55 (Tropic.Pack.spot (Nat.pow 21 0)) q56 :);
                                         have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q59 _ q57 :); (Tropic.Lin.finish q6 q16 true q9 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q6 _ 2 q9 21 rfl rfl)
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.spot (Nat.pow 21 0)))))
                                         (Tropic.Lin.plus _ _ _ _ _ q47 _ q60) 0 (@Tropic.checked q6 q16 _ 21 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :);
                                         have q67 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 2 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q11 21 rfl rfl) q66 q30 (Tropic.Mag.twoMark q6 q26) :);
                                         have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q12 21 rfl rfl) q41 (Tropic.Step.cmp_link _ q31 _ _ q66 q30) _
                                         (Tropic.Mag.plus _ _ _ _ q42 _ q67) q68 :); (Tropic.Mag.finish _ _ q69 :)
                                       exact Classical.byContradiction q70)⟩
  · rintro ⟨s,k⟩
    have h := stock_fine s
    exact ⟨h, fun ω => by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := ω.eval (Input.joint z x r)
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := q2 - Input.normOre z x
                           let q7 := max q6 0
                           let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
                           let q9 := Scale.R.val (Scan.h ω (Batch.duet (stockpile x) r))
                           let q10 := Scale.R.val (Batch.rate (stockpile x) ω)
                           let q11 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q2 - q9) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                              q8) (Tropic.fork q5 4 (fun h => q6) fun h => Input.normOre z x))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q7 q6) fun h =>
                             Tropic.Step.zero q5)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q9 q10) fun h => q10) (Tropic.fork q5 11 (fun h => q9) fun h => Input.normOre z x - q10))) }
                           have q12 := Tropic.spot_intro q5 q11 7 (Tropic.Op.sub q5 q7 q6) 25 rfl rfl
                           have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 4 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 25 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
                           have q14 := Tropic.spot_intro q5 q11 8 (Tropic.Step.zero q5) 25 rfl rfl
                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q8 25 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q5 q11 2 q7 25 rfl rfl) (Tropic.Op.subRow q5 q7 (Tropic.Step.zero q5))
                           have q16 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q15)
                           have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 25 rfl rfl) q2 _
                             (@Tropic.spot_intro q5 _ 6 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q16
                           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) q10 _ (@Tropic.spot_intro q5 q11 10 q10 25 rfl rfl) _ _
                             (@Tropic.spot_intro q5 q11 5 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q10))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 0 _ 25 rfl rfl) q9 _ (@Tropic.spot_intro q5 q11 11 q9 25 rfl rfl) q2 _
                             (@Tropic.spot_intro q5 q11 6 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))
                           have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 9 _ 25 rfl rfl) q10 _ (@Tropic.spot_intro q5 q11 10 q10 25 rfl rfl) q9 _ (@Tropic.spot_intro q5 q11 11 q9 25 rfl rfl)
                             (@Tropic.Op.subRow q5 q9 q10)) _ q18
                           have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                           have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                           let q24 := Tropic.Step.two q5
                           have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) (Tropic.Step.one q5) (q2 - q9)) (@Iff.refl _) (Reads.approx (stock_joint ω h r))
                           have q32 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                           have q40 := @RTrop.le z.G (Scan.h ω (Batch.duet (stockpile x) r)) (Batch.rate (stockpile x) ω)
                           have q41 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 q10)) (Tropic.Op.leSub q5 q9 q10) (Iff.mp q40 (k ω))
                           have q42 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q11 9 _ 25 rfl rfl) q41
                           have q44 := Tropic.spot_intro q5 q11 1 (Tropic.Step.one q5) 25 rfl rfl
                           have q62 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                           have q64 := fun (q1 : ¬AlmostLE (Scale.v z.G) q2 (Input.normOre z x)) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v z.G) (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                             have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q34 := (fun (q23 : ¬Tropic.Cmp q5 q24 q7 q8) =>
                             have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q8 25 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8))
                             (Tropic.Lin.ofGood _ _ false q7 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 25 3)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q30 :);
                             (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q11 2 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                             (Nat.pow 25 3)))) q31 0 q32 q28 :) :); have q37 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q35 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q22 :);
                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q28 q35 :) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                             (Nat.pow 25 8)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q14 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q38) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
                             (Tropic.spot_intro q5 q11 2 q7 25 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q48 := (fun (q43 : Tropic.Promo q5 false q8
                             (Input.normOre z x - q10)) => have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q24 q7 _ (Tropic.spot_intro q5 q11 2 q7 25 rfl rfl) q8 _
                             (Tropic.spot_intro q5 q11 3 q8 25 rfl rfl) (Classical.byContradiction q34) q28 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q11 _ q24 q8 _ (Tropic.spot_intro q5 q11 3 q8 25 rfl rfl) _ _
                             (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q43) (@Tropic.Step.cmp_link q5 q24 q7 q8 (Classical.byContradiction q34) q28) (@Tropic.Mag.twoMark q5 _))) :);
                             have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) _ _ q44 (@Iff.mp _ _ (@Iff.refl _) (@stock_rate z a x ω h)) (@Tropic.Step.cmp_link q5 q24 q8 _
                             (@Tropic.Step.promo_cmp q5 q8 _ _ q43) (@Tropic.Step.cmp_link q5 q24 q7 q8 (Classical.byContradiction q34) q28)) _ q46 (@Tropic.checked q5 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
                             have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 12 _ 25 rfl rfl) q48 :); have q56 := (fun (q53 : Tropic.Good q5 true true q8) => have q54 := (Tropic.Step.sign_zero _ q8
                             (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q28 q54 :) :); have q58 := (fun (q3 : ¬Tropic.Promo q5 true q8 (q2 - q9)) =>
                             have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (@Tropic.Lin.ofNotPromo q5 q11 q8 _ _ _
                             (@Tropic.spot_intro q5 q11 0 _ 25 rfl rfl) q3) :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q42 _ q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.plus _ _ _ _ _ q20 _ q39) _ q51 :); (Tropic.Lin.finish q5 q11 true q8 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q5 _ 3 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 25 0)))))) q52 0 (@Tropic.checked q5 q11 _ 25 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q34) q28 :); have q61 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q24 q7 _ (Tropic.spot_intro q5 q11 2 q7 25 rfl rfl) q8 _
                             (Tropic.spot_intro q5 q11 3 q8 25 rfl rfl) (Classical.byContradiction q34) q28 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q11 _ q24 q8 _ (Tropic.spot_intro q5 q11 3 q8 25 rfl rfl) _ _
                             (@Tropic.spot_intro q5 q11 0 _ 25 rfl rfl) q59 q60 (@Tropic.Mag.twoMark q5 _))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 (q2 - q9) 25 rfl rfl) _ _ q44 q27
                             (Tropic.Step.cmp_link _ q24 _ _ q59 q60) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                           exact Classical.byContradiction q64)⟩

theorem clear_prod {y : z.Ore b} {r s} (hr : z.Clear x r) (hs : z.Clear y s) :
    z.Clear (z.prodOre x y) (z.prodVoice r s) := by
  rw [stock_clear,stock_prod]
  exact (stock_clear.mp hr).pair (stock_clear.mp hs)

open Classical

def lot (x : Batch a) : (C z).Zone a :=
  if h : x.Ready then x.zone h else ⊥

theorem lot_eq {x : Batch a} (h : x.Ready) : lot x = x.zone h := dif_pos h

/-- Thus cold zone. -/
def ingot (x : z.Ore a) := lot (stockpile x)

theorem ingot_eq (h : z.Fine x) : ingot x = (stockpile x).zone (stock_ready h) := lot_eq _

theorem legal_ingot (z : Input) :
    Legal (fun (a : z.Reg) (x : z.Ore a) (_ : z.Fine x) => ingot x) := by
  simp +contextual only [ingot_eq]
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                Plot.app
                  (Plot.app
                    (Plot.app (Batch.legal_zone J_2)
                      (Plot.app (Plot.asLegal ‹Plot x› J_2)
                        (Plot.app (legal_ieval_const r J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                    (Transfer.Prog.plot_read
                      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2)
                      (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2)
                      (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
                        (fun ρ => Bundle ρ.1.2.C ρ.2)
                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
                          (legal_auto
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
                              z.2)
                            J_2)
                          (plot_val
                            (Plot.app (Plot.asLegal ‹Plot x› J_2)
                              (Plot.app (legal_ieval_const r J_2)
                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                        (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                  (plot_proof fun i => stock_ready (x_2 i))

theorem prod_ingot {y : z.Ore b} (hx : z.Fine x) (hy : z.Fine y) :
    ingot (z.prodOre x y) = (ingot x).prod (ingot y) := by
  rw [ingot, stock_prod,lot_eq ((stock_ready hx).pair (stock_ready hy)),
    ingot_eq hx,ingot_eq hy]
  exact Batch.zone_pair ..

theorem proj_ingot {y : z.Ore b} (hx : z.Fine x) (f : z.Map a b) (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle
  (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
  (fun ρ => Projects (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle
  (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% ρ.1).1).2)) (Input.Map z a b) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C
  (delta% (delta% ρ.1).2)) (fun ρ => Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
  (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape
  (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
  (delta% a.1)) (delta% b.1)) x) y) f))) :
    (ingot x).image f = ingot y := by
  have p : (stockpile x).Project (stockpile y) f := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle capture.C capture_1} {y : Bundle capture.C capture_2} (f : Shape.Hom capture_1 capture_2), Projects x y f → Ctx.Project (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Bundle.ctx (prim capture x)) (Bundle.ctx (prim capture y)) (DFunLike.coe (β := fun (x : Shape.Label capture_1) => Shape.Label capture_2) (liftHom f)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        let q18 := Input.Ore z a
        let q62 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        let q63 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q62 a.val
        have q70 := fun (q46 : ShelfModel.Stage) => have q68 := (fun (q47 : ShelfModel.Sample → Frame) (q48 : Rep q46 z.f q47) => have q66 := (fun (q49 : Reidx q46) (q50 : (i : ShelfModel.Sample) → Shape (q47 (q49.run i)).g)
          (q51 : Rep q49.stage a.val q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q47 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q48 q49) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q50 q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q53 :); have q65 := (fun (q55 : Reidx q49.stage)
          (q56 : (i : ShelfModel.Sample) → Bundle (q47 (q49.run (q55.run i))).C (q50 (q55.run i))) (q57 : Rep q55.stage x q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q47 (q49.run (q55.run i)))
          (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q48 q49) q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q50 (q55.run i)) q58 (@Rep.reidx _ q8 _ a.val q50 q51 q55) :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q18 _ x _ q56 q59 q57 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q59 :);
          have q64 := (@Transfer.Prog.fits q55.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q18 q63 x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q47 (q49.run (q55.run i))⟩, q50 (q55.run i)⟩, q56 i⟩) q60 q61 :);
          (Transfer.doneBase q55.stage _ q64 :) :); (Transfer.discharge _ _ q18 _ _ q54 q65 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q46 _ _ _ _ (@Transfer.Prog.models_push q46 (PUnit.{1}) _ q4 _ z.f _ q47
          (@Transfer.Prog.models_empty q46) q48)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Frame) q68 :)
        have q99 := fun (q75 : ShelfModel.Stage) => have q97 := (fun (q76 : ShelfModel.Sample → Frame) (q77 : Rep q75 z.f q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q76
          (@Transfer.Prog.models_empty q75) q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q78 :); have q96 := (fun (q80 : Reidx q75) (q81 : (i : ShelfModel.Sample) → Shape (q76 (q80.run i)).g)
          (q82 : Rep q80.stage b.val q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q76 (q80.run i)) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q77 q80) :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q81 q83 q82 :); have q85 := (@Transfer.Prog.rep_readType q80.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q62 b.val) (fun i => ⟨⟨PUnit.unit, q76 (q80.run i)⟩, q81 i⟩) q84 :); have q94 := (fun (q86 : Reidx q80.stage) (q87 : (i : ShelfModel.Sample) → Bundle (q76
          (q80.run (q86.run i))).C (q81 (q86.run i))) (q88 : Rep q86.stage y q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q76 (q80.run (q86.run i))) (@Transfer.Prog.models_empty q86.stage)
          (Rep.reidx (Rep.reidx q77 q80) q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q81 (q86.run i)) q89 (@Rep.reidx _ q8 _ b.val q81 q82 q86) :); have q91 := (Transfer.Prog.models_push _
          (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q87 q90 q88 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q90 :); have q93 := (@Transfer.Prog.fits q86.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q62 b.val) y) (batches b) (fun i => ⟨⟨⟨PUnit.unit, q76 (q80.run (q86.run i))⟩, q81 (q86.run i)⟩, q87 i⟩) q91 q92 :);
          (Transfer.doneBase q86.stage _ q93 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q85 q94 :) :); (Transfer.discharge _ _ q8 _ _ q79 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type 2) Frame) q97 :)
        have q119 := fun (q1 : ShelfModel.Stage) => have q117 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q115 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q113 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
          (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q13 :); have q112 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Bundle (q2
          (q5.run (q9.run (q15.run i)))).C (q6 (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run i)) q19
          (@Rep.reidx _ q8 _ b.val q10 q11 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q20 :); have q110 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q9.run
          (q15.run (q22.run i))))).C (q10 (q15.run (q22.run i)))) (q24 : Rep q22.stage y q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q15) q22 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10
          (q15.run (q22.run i))) q28 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q22) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q29 :); have q108 := (fun (q31 : Reidx q22.stage)
          (q32 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q15.run (q22.run (q31.run i))))) (q10 (q15.run (q22.run (q31.run i))))) (q33 : Rep q31.stage f q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q2 (q5.run (q9.run (q15.run (q22.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ z.f _ q25 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i =>
          q6 (q9.run (q15.run (q22.run (q31.run i))))) q34 (Rep.reidx q27 q31) :); have q36 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q22) q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q22.run (q31.run i)))) q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q18 _ x _ (fun i => q16 (q22.run (q31.run i))) q37
          (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q22) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ (fun i => q23 (q31.run i)) q38
          (@Rep.reidx _ _ _ y q23 q24 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q32 q39 q33 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q40 :); have q107 := (fun (q42 : Reidx q31.stage) (q43 : ∀ (i : ShelfModel.Sample), Projects (q16 (q22.run (q31.run (q42.run i)))) (q23 (q31.run (q42.run i))) (q32 (q42.run i))) =>
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q22.run (q31.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ q25 q31) q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q22.run (q31.run (q42.run i)))))) q44 (Rep.reidx (Rep.reidx q27 q31) q42) :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q18 _ x _ (fun i => q16 (q22.run (q31.run (q42.run i)))) q45 (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q22) q31) q42) :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q71 :); have q73 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) q63 (stockpile x) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q22.run (q31.run (q42.run i))))))⟩, q6 (q9.run (q15.run (q22.run (q31.run (q42.run i)))))⟩) (fun i => prim (q2 (q5.run (q9.run (q15.run (q22.run
          (q31.run (q42.run i))))))) (q16 (q22.run (q31.run (q42.run i))))) q45 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q22.run (q31.run (q42.run i))))) q73
          (@Rep.reidx _ q8 _ b.val _ q36 q42) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ _ _ q8 q62 b.val _ _ q44
          (@Rep.reidx _ q8 _ b.val _ q36 q42)) (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q23 q24 q31) q42)) :); have q101 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q63 (stockpile x)) b.val) (stockpile y) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
          (q5.run (q9.run (q15.run (q22.run (q31.run (q42.run i))))))⟩, q6 (q9.run (q15.run (q22.run (q31.run (q42.run i)))))⟩, prim (q2 (q5.run (q9.run (q15.run (q22.run (q31.run (q42.run i))))))) (q16 (q22.run (q31.run
          (q42.run i))))⟩, q10 (q15.run (q22.run (q31.run (q42.run i))))⟩) (fun i => prim (q2 (q5.run (q9.run (q15.run (q22.run (q31.run (q42.run i))))))) (q23 (q31.run (q42.run i)))) q74 q100 :); have q102 := (Transfer.Prog.models_push _
          (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ (fun i => q32 (q42.run i)) q101 (@Rep.reidx _ _ _ f q32 q33 q42) :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => Ctx.Project (Bundle.ctx ρ.1.1.1.2)
          (Bundle.ctx ρ.1.2) (DFunLike.coe (liftHom ρ.2))) _ _ q102 :); have q105 := (fun (q104 : ShelfModel.Sample) => q0 _ _ _ _ (q43 q104) :); have q106 := (Transfer.finish (Batch.Project (stockpile x) (stockpile y) f) _ q103 q105 :);
          (Transfer.doneBase q42.stage _ q106 :) :); (Transfer.dischargeProof _ _ _ h _ q41 q107 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q30 q108 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q21 q110 :) :);
          (Transfer.discharge _ _ q18 _ _ q14 q112 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q113 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q115 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q117 :)
        exact Transfer.doneClose _ _ q119); clear x proj_ingot y hx f h; intro capture capture capture x y f h); exact prim_project _ h
  rw [ingot_eq hx, ingot, lot_eq (p.ready (stock_ready hx))]
  exact p.image _ _

theorem dim_ingot (h : z.Fine x) :
    z.normOre x =ₐ[z.G.v] (ingot x).dim.val := by
  rw [ingot_eq h,Batch.zone,Batch.sale_dim]
  exact stock_rate _ h

theorem reads_cap {ω : Oracle.Eye} {r : Oracle.Read} {y : z.G.R} {p : Oracle.Worlds → Prop}
    {b : ℝˢ} (h : Reads z ω r y) (hp : On z p)
    (g : ∀ w, p w → r w ≤ₐ[z.G.v] b) : y.val ≤ₐ[z.G.v] b := by
  have k := hp.eval_ale ω h.bounded (Oracle.bounded_const b)
    fun w t => by rw [iconst_apply]; exact g w t
  rw [Oracle.Observer.eval_const] at k
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val y - b
   let q6 := max q5 0
   let q7 := Tropic.Step.zero q4
   let q8 := Tropic.Op.sub q4 q6 q7
   let q9 := ω.eval r
   let q10 := max (q9 - b) 0
   let q11 := Tropic.Step.one q4
   let q12 := Tropic.Op.sub q4 q6 q5
   let q13 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q11) fun h => q6)) (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4 (fun h => q5)
                                      fun h => b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Scale.R.val y) (Tropic.fork q4 7 (fun h => q12) fun h => q7)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q9 - Scale.R.val y) fun h => q9)
     (Tropic.fork q4 11 (fun h => q9 - b) fun h => Tropic.Op.sub q4 q10 (q9 - b)))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 7 q12 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 25 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q8 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 8 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 25 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
   have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 4 q5 25 rfl rfl) b _ (@Tropic.spot_intro q4 _ 5 b 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 25 rfl rfl)
     (@Tropic.Op.subRow q4 _ b))) _ q16
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 11 (q9 - b) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 b 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 10 q9 25 rfl rfl) (Tropic.Op.subRow q4 q9 b)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 12 _ 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 11 (q9 - b) 25 rfl rfl) q10 _
     (@Tropic.spot_intro q4 q13 0 q10 25 rfl rfl) (@Tropic.Op.subRow q4 q10 _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 25 rfl rfl) q9 _ (@Tropic.spot_intro q4 q13 10 q9 25 rfl rfl)
     (@Tropic.Op.subRow q4 q9 _))) _ q19
   have q21 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
   have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
   have q23 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q13 8 q7 25 rfl rfl) q22
   let q26 := Tropic.Step.two q4
   have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q11 q10) (@Iff.refl _) k
   have q31 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q13 8 q7 25 rfl rfl) rfl
   have q35 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have q43 := Tropic.spot_intro q4 q13 9 (q9 - Scale.R.val y) 25 rfl rfl
   have q52 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q13 12 _ 25 rfl rfl) (Tropic.Op.maxX q4 (q9 - b) q7)
   have q64 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q66 := fun (q1 : ¬AlmostLE (Scale.v z.G) (Scale.R.val y) b) => have q28 := (fun (q27 : ¬Tropic.Cmp q4 (Scale.v z.G) q11 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q29) :); have q37 := (fun (q25 : ¬Tropic.Cmp q4 q26 q6 q8) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 3 q8 25 rfl rfl) q25 :); have q33 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 8)) q31 (Tropic.Pack.spot (Nat.pow 25 3)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q33 :); (Tropic.Lin.finish q4 q13 false q6 false
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q13 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q34 0 q35 q30 :) :); have q39 := (fun (q24 : ¬Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ _ _ _
     (byContradiction q37) q30 (Tropic.Op.maxComp q4 q5 q7 q24) :); have q40 := (Tropic.Step.of_zero _ _ true (byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q13 7 q12 25 rfl rfl) q40 :);
     have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q41 :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q37) q30 :);
     have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q11 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 25 rfl rfl) (byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q4 (Scale.v z.G)) :);
     have q50 := (fun (q44 : Tropic.Promo q4 false q8 (q9 - Scale.R.val y)) => have q46 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q45 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q4 q13 _ _
     (@Tropic.Mag.weak q4 q13 _ q26 q6 _ (Tropic.spot_intro q4 q13 2 q6 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 3 q8 25 rfl rfl) (byContradiction q37) q30 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q26 q8 _
     (Tropic.spot_intro q4 q13 3 q8 25 rfl rfl) _ _ q43 (Tropic.Step.promo_cmp _ _ _ _ q44) q45 (@Tropic.Mag.twoMark q4 _))) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q4 q13 1 q11 25 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Reads.approx z ω r y h)) q46 _ q48 (@Tropic.checked q4 q13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q59 := (fun (q56 : Tropic.Good q4 true true q8) => have q57 := (Tropic.Step.sign_zero _ q8
     (Tropic.Op.maxY q4 q5 q7) q56 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q37) q30 q57 :) :); have q61 := (fun (q2 : ¬Tropic.Promo q4 true q8 q10) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 0 q10 25 rfl rfl) q2 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q51 (Tropic.Pack.spot (Nat.pow 25 12)) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q50) _ q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q42) _ q54 :); (Tropic.Lin.finish q4 q13 true q8 true (Tropic.Pack.spot
     (Nat.pow 25 3)) (@Tropic.spot_intro q4 _ 3 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
     (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 12))))) q55 0 (@Tropic.checked q4 q13 _ 25 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q61) :);
     have q63 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q26 q6 _ (Tropic.spot_intro q4 q13 2 q6 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 3 q8 25 rfl rfl) (byContradiction q37) q30
     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q26 q8 _ (Tropic.spot_intro q4 q13 3 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 0 q10 25 rfl rfl) q62 q45 (@Tropic.Mag.twoMark q4 _))) :);
     have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q11 25 rfl rfl) q29 (Tropic.Step.cmp_link _ q26 _ _ q62 q45) _ q63 q64 :); (Tropic.Mag.finish _ _ q65 :)
   exact byContradiction q66)

theorem ht_ingot (h : z.Fine x) :
    (ht (ingot x)).val ≤ₐ[z.G.v] z.feeOre x := by
  rw [ingot_eq h]
  apply reads_cap (Batch.ht_reads ..) on_true
  intro w _
  have : (stockpile x).wallet w ≤ z.feeOre x := by
    (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) {x : Bundle F.C capture} (w : Oracle.World), (fun w => SlotList.total (prim F x).l (F.reader.fee w)) w ≤ Frame.feeOre F x from (by
        set_option backward.isDefEq.respectTransparency false in
        have q17 := @ieval._proof_1 Oracle.Worlds (fixed ℝ) (Batch.wallet (stockpile x)) w
        have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Frame) (q20 : Rep q18 z.f q19) => have q37 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Shape (q19 (q21.run i)).g)
          (q23 : Rep q21.stage a.val q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q19 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q22 q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q25 :); have q35 := (fun
          (q27 : Reidx q21.stage) (q28 : (i : ShelfModel.Sample) → Bundle (q19 (q21.run (q27.run i))).C (q22 (q27.run i))) (q29 : Rep q27.stage x q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
          (fun i => q19 (q21.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q21) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q22
          (q27.run i)) q30 (@Rep.reidx _ _ _ a.val q22 q23 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q28 q31 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q31 :); have q34 := (@Transfer.Prog.fits q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
          prim ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) (batches a) (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run (q27.run i))⟩, q22 (q27.run i)⟩, q28 i⟩) q32 q33 :);
          (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q26 q35 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18
          (PUnit.{1}) _ _ _ z.f _ q19 (@Transfer.Prog.models_empty q18) q20)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Frame) q39 :)
        have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q66 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q64 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :); have q62 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q6.run (q12.run i)))).C (q7 (q12.run i)))
          (q14 : Rep q12.stage x q13) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q6) q12) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run i)) q42 (@Rep.reidx _ _ _ a.val q7 q8 q12) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q13 q43 q14 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q44 :);
          have q46 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
          (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (stockpile x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run i)))⟩, q7 (q12.run i)⟩) (fun i => prim (q2 (q4.run
          (q6.run (q12.run i)))) (q13 i)) q43 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.wallet._proof_1 z a (stockpile x)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Oracle.World) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q48 (@Transfer.tr_std q12.stage Type ℝ) :); have q50 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds
          (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Batch.wallet
          (stockpile x)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => SlotList.total (prim (q2 (q4.run (q6.run (q12.run i)))) (q13 i)).l ((q2 (q4.run (q6.run (q12.run i)))).reader.fee w)) q49 q47 :);
          have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.feeOre._proof_1 z a x) _ q44 :); have q60 := (fun (q15 : ShelfModel.Sample → Oracle.World) (q16 : Rep q12.stage w q15) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ w _ q15 q50 q16 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (Batch.wallet (stockpile x)) w) _ (fun i => SlotList.total (prim (q2 (q4.run (q6.run (q12.run i)))) (q13 i)).l
          ((q2 (q4.run (q6.run (q12.run i)))).reader.fee (q15 i))) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q51) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (Input.feeOre z x) _ (fun i => Frame.feeOre (q2 (q4.run (q6.run (q12.run i)))) (q13 i)) q52 q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q54 :); have q58 := (fun (q56 : ShelfModel.Sample) => @q0 (q2
          (q4.run (q6.run (q12.run q56)))) (q7 (q12.run q56)) (q13 q56) (q15 q56) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q55 q58) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q12.stage Type Oracle.World) q60 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q11 q62 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q64 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q66 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q68 :)
        exact Transfer.doneClose _ _ q70); clear x ht_ingot h w; intro F capture x w); exact Finset.sum_le_sum fun _ _ => (F.reader.cap w).offer _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval (Batch.wallet (stockpile x)) w
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := q2 - Input.feeOre z x
   let q6 := max q5 0
   let q7 := Tropic.Op.sub q4 q6 q5
   let q8 := Tropic.Step.zero q4
   let q9 := Tropic.Op.sub q4 q6 q8
   let q10 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q5) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => q9) fun h => q8)) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q8)
   have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
   have q14 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q8)
   have q15 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) q14
   have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q13) (Tropic.Pack.spot (Nat.pow 11 4)) q15
   have q17 := @Iff.mp _ (Tropic.Good q4 true true q5) (Tropic.Op.leSub q4 q2 (Input.feeOre z x)) this
   have q18 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q10 1 q5 11 rfl rfl) q17
   let q22 := Tropic.Step.one q4
   have q26 := fun (q24 : Tropic.Good q4 false false q22) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
   have q28 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q10 4 q8 11 rfl rfl) rfl
   have q32 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
   have q45 := fun (q1 : ¬AlmostLE (Scale.v z.G) q2 (Input.feeOre z x)) => have q23 := (fun (q21 : ¬Tropic.Cmp q4 (Scale.v z.G) q22 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
     (byContradiction q23) q26 :); have q34 := (fun (q20 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q9) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 3 q9 11 rfl rfl) q20 :);
     have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q28 (Tropic.Pack.spot (Nat.pow 11 3)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q10 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q30 :);
     (Tropic.Lin.finish q4 q10 false q6 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q10 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q31 0 q32 q27 :) :); have q36 := (fun
     (q19 : ¬Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q34) q27 (Tropic.Op.maxComp q4 q5 q8 q19) :); have q37 := (Tropic.Step.of_zero _ _ true (byContradiction q36) :);
     have q38 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q18 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) q38 :); have q43 := (fun (q40 : Tropic.Good q4 true true q9) => have q41 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q4 q5 q8) q40 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q34) q27 q41 :) :);
     (Tropic.Lin.finish q4 q10 true q9 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
        (Tropic.Lin.plus _ _ _ _ _ q16 _ q39) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q43 :)
   exact byContradiction q45)

theorem fee_ingot (h : z.Fine x) (f : z.Map a b) :
    Oracle.master.eval (z.feeMap x f) =ₐ[z.G.v] ((ingot x).image f).dim.val := by
  rw [ingot_eq h,show z.feeMap x f = ((stockpile x).scan f).one.reader from by (suffices q0 : ∀ (capture : Frame)
                                                                                  (capture_1 capture_2 : Shape capture.g) {x : Bundle capture.C capture_1} (f : Shape.Hom capture_1 capture_2), Frame.feeMap capture x f = fun
                                                                                  (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) none
                                                                                  (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (prim capture x)) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx
                                                                                  (prim capture x)).Ω (α := Catalog.Sym
                                                                                  (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label capture_1) => Shape.Label capture_2)
                                                                                                                   (liftHom f) }) (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label capture_1) =>
                                                                                                                                               Shape.Label capture_2) (liftHom f) })) from (by
                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                   let q7 := Input.shapes z
                                                                                   let q32 := stockpile x
                                                                                   let q33 := Batch.stage q32
                                                                                   let q34 := Scan.one (Batch.scan q32 f)
                                                                                   have q58 := fun (q35 : ShelfModel.Stage) => have q56 := (fun (q36 : ShelfModel.Sample → Frame) (q37 : Rep q35 z.f q36) => have q54 := (fun (q38 : Reidx q35)
                                                                                     (q39 : (i : ShelfModel.Sample) → Shape (q36 (q38.run i)).g) (q40 : Rep q38.stage a.val q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                                     (fixed Frame) _ z.f _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :); have q42 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Shape ρ.2.g) q7 _ a.val _ q39 q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q42 :); have q52 := (fun
                                                                                     (q44 : Reidx q38.stage) (q45 : (i : ShelfModel.Sample) → Bundle (q36 (q38.run (q44.run i))).C (q39 (q44.run i))) (q46 : Rep q44.stage x q45) =>
                                                                                     have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q36 (q38.run (q44.run i)))
                                                                                     (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q37 q38) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     Shape ρ.2.g) q7 _ a.val _ (fun i => q39 (q44.run i)) q47 (@Rep.reidx _ q7 _ a.val q39 q40 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     Bundle ρ.1.2.C ρ.2) (Input.Ore z a) _ x _ q45 q48 q46 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                                                                                     (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q48 :); have q51 := (@Transfer.Prog.fits q44.stage
                                                                                     ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => prim ρ.1.1.2 ρ.2)
                                                                                     (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z a) (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x)
                                                                                     (batches a) (fun i => ⟨⟨⟨PUnit.unit, q36 (q38.run (q44.run i))⟩, q39 (q44.run i)⟩, q45 i⟩) q49 q50 :); (Transfer.doneBase q44.stage _ q51 :) :);
                                                                                     (Transfer.discharge _ _ (Input.Ore z a) _ _ q43 q52 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q35 _ _ _ _
                                                                                     (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ z.f _ q36 (@Transfer.Prog.models_empty q35) q37)) q54 :) :);
                                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 2) Frame) q56 :)
                                                                                   have q65 := @Scan.tap._proof_1 z q33 (Batch.scan q32 f) (cold z) 1
                                                                                   have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q84 := (fun (q4 : Reidx q1)
                                                                                     (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q82 := (fun (q8 : Reidx q4.stage)
                                                                                     (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                                                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :);
                                                                                     have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :); have q80 := (fun (q14 : Reidx q8.stage)
                                                                                     (q15 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q8.run (q14.run i)))).C (q5 (q8.run (q14.run i)))) (q16 : Rep q14.stage x q15) =>
                                                                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run i))))
                                                                                     (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q14.run i))) q17 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q14) :);
                                                                                     have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q14.run i)) q18 (Rep.reidx q10 q14) :);
                                                                                     have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q19 :); have q78 := (fun (q21 : Reidx q14.stage)
                                                                                     (q22 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q14.run (q21.run i)))) (q9 (q14.run (q21.run i)))) (q23 : Rep q21.stage f q22) =>
                                                                                     have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                                     (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Rep.reidx
                                                                                     (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q14) q21 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _
                                                                                     (fun i => q5 (q8.run (q14.run (q21.run i)))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
                                                                                     (q14.run (q21.run i))) q27 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q14) q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore z a) _ x _ (fun i => q15 (q21.run i)) q28 (@Rep.reidx _ _ _ x q15 q16 q21) :); have q30 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ q22 q29 q23 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                     (@Input.feeMap._proof_1 z a b x f) _ q30 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _
                                                                                     (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q27 (@Rep.reidx _ _ _ x q15 q16 q21)) :); have q60 := (@Transfer.Prog.models_push q21.stage
                                                                                     ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                                                                     (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) q32 (fun i => ⟨⟨PUnit.unit, q2
                                                                                     (q4.run (q8.run (q14.run (q21.run i))))⟩, q5 (q8.run (q14.run (q21.run i)))⟩) (fun i => prim (q2 (q4.run (q8.run (q14.run (q21.run i))))) (q15
                                                                                     (q21.run i))) q27 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.stage._proof_1 z a q32) _ q60 :);
                                                                                     have q62 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q33 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q14.run
                                                                                     (q21.run i))))⟩) (fun i => Bundle.ctx (prim (q2 (q4.run (q8.run (q14.run (q21.run i))))) (q15 (q21.run i)))) q25 q61 :);
                                                                                     have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q25 :); have q64 := (@Transfer.Prog.models_push q21.stage
                                                                                     ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                                     (fixed Frame) Transfer.Prog.empty z.f) q33) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q21.run i))))⟩, Bundle.ctx (prim (q2 (q4.run
                                                                                     (q8.run (q14.run (q21.run i))))) (q15 (q21.run i)))⟩) (fun i => none) q62 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                     (@Batch.scan._proof_1 z a q32 b f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q22 (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _ q60
                                                                                     (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q10 q14) q21)) q23) :); have q67 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                                                     Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                                                     (q8.run (q14.run (q21.run i))))⟩) (fun i => none) q25 q63 :); have q68 := (@Transfer.Prog.models_push q21.stage
                                                                                     ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
                                                                                     (cold z)) q33 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q21.run i))))⟩, none⟩) (fun i => Bundle.ctx (prim (q2 (q4.run (q8.run (q14.run
                                                                                     (q21.run i))))) (q15 (q21.run i)))) q67 q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q68
                                                                                     (@Transfer.tr_std q21.stage ℝ 1) :); have q70 := (@Transfer.Prog.models_push q21.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
                                                                                     (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q33) (Transfer.Prog.push
                                                                                     ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                                                     ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
                                                                                     (cold z)) q33) 1) (Batch.scan q32 f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q21.run i))))⟩, none⟩, Bundle.ctx (prim (q2 (q4.run (q8.run
                                                                                     (q14.run (q21.run i))))) (q15 (q21.run i)))⟩, 1⟩) (fun i => { Dest := Shape.Label (q9 (q14.run (q21.run i))), fn := DFunLike.coe (liftHom
                                                                                     (q22 i)) }) q69 q66 :); have q71 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
                                                                                     (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q33 (cold z)) (Transfer.Prog.push
                                                                                     ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                                     (fixed Frame) Transfer.Prog.empty z.f) q33) (cold z)) q34 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q21.run i))))⟩, Bundle.ctx (prim (q2
                                                                                     (q4.run (q8.run (q14.run (q21.run i))))) (q15 (q21.run i)))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run
                                                                                     (q8.run (q14.run (q21.run i))))).C)) (Bundle.ctx (prim (q2 (q4.run (q8.run (q14.run (q21.run i))))) (q15 (q21.run i)))) (OfNat.ofNat (nat_lit 1))
                                                                                     (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q21.run i))))).C)) (Bundle.ctx (prim (q2 (q4.run (q8.run
                                                                                     (q14.run (q21.run i))))) (q15 (q21.run i))))) { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q14.run (q21.run i))))).g) (q9 (q14.run
                                                                                                                                       (q21.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q8.run (q14.run
                                                                                                                                       (q21.run i))))).g) (q5 (q8.run (q14.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run (q8.run (q14.run
                                                                                                                                       (q21.run i))))).g) (q9 (q14.run (q21.run i)))) (liftHom (q22 i)) })
                                                                                     (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q8.run (q14.run (q21.run i))))).g) (q9 (q14.run (q21.run i))), fn := DFunLike.coe (β := fun
                                                                                                  (x : Shape.Label (g := (q2 (q4.run (q8.run (q14.run (q21.run i))))).g) (q5 (q8.run (q14.run (q21.run i))))) => Shape.Label (g := (q2 (q4.run
                                                                                                  (q8.run (q14.run (q21.run i))))).g) (q9 (q14.run (q21.run i)))) (liftHom (q22 i)) })) q64 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q70) :);
                                                                                     have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q33 (cold z) q34) _ q71 :); have q73 := (Transfer.tr_eq _ _ (Input.feeMap z x f)
                                                                                     (Reel.reader q34) _ _ q31 q72 :); have q76 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q14.run (q21.run q74))))) (q5 (q8.run (q14.run
                                                                                     (q21.run q74)))) (q9 (q14.run (q21.run q74))) (q15 (q21.run q74)) (q22 q74) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q73 q76) :) :);
                                                                                     (Transfer.discharge _ _ (Input.Map z a b) _ _ q20 q78 :) :); (Transfer.discharge _ _ (Input.Ore z a) _ _ q13 q80 :) :); (Transfer.discharge _ _ q7 _ _
                                                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                                     (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q82 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                                     (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q86 :)
                                                                                   exact Transfer.doneClose _ _ q88); clear x fee_ingot h f; intro capture capture capture x f); rfl]
  exact (Batch.sale_record ..).reads.approx
