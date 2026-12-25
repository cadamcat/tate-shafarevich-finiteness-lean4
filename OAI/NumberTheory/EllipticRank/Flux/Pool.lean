-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.Flux.Rich

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

/-- Internal eligibility lists. -/
def Book (z : FQ.Input) : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).C.Key → Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))

/-- Richness data from Stage Broad; used for Cash quotations and prediction. -/
structure Pool (z : FQ.Input) where
  book : Book z
  rich : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).C.Key → Prop)) (fun ρ => Inv.Palette.Rich (delta% (delta% ρ.1).2).extra (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
    (delta% ρ.2).C.Key → Prop) (Book z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) book))
  [small : z.G.Small z.Ω]

/-- PP recipe from an ore and two outlet maps. -/
structure Dye (F : FQ.Frame) (B : Shape F.g) where
  src : Shape F.g
  batch : Bundle F.C src
  trap : Shape F.g
  out : src.Hom B
  lock : src.Hom trap

def Dye.Allowed {F : FQ.Frame} {B : Shape F.g} (d : Dye F B) (book : F.C.Key → Prop) :=
  ∀ i, book (d.batch.l.slot i)

/-- Raw PP recipes without the constraints of `Paint`. -/
def Raw (z : FQ.Input) (B : z.shapes) : NSA.Obj.{1} :=
  Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Dye (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) B)

namespace Pool

/-- PP (positive-primitive) recipe in bounds: ore with lock constraint and output. -/
structure Paint (r : Pool z) (B : z.Reg) where
  src : z.Reg
  batch : z.Ore src
  trap : z.Reg
  out : z.Map src B
  lock : z.Map src trap
  fine : z.Fine batch
  allowed : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) × ((delta% (delta% (delta% ρ.1).1).2).C.Key → Prop)) (fun ρ =>
    ∀ (i : (delta% (delta% ρ.1).2).l.I), (delta% ρ.2) ((delta% (delta% ρ.1).2).l.slot i)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2).C.Key → Prop) (Book z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z src) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% src.1)) batch) (delta% r.1)))

variable {r : Pool z} {B : z.Reg}

namespace Paint

set_option maxHeartbeats 4000000 in
def raw (d : r.Paint B) : Raw z B.val :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ =>
    Dye (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (fun ρ =>
    { src := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2), batch := (delta% (delta% (delta% (delta% ρ.1).1).1).2), trap := (delta% (delta% (delta% ρ.1).1).2), out := (delta% (delta% ρ.1).2), lock := (delta% ρ.2) })
    (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2))
    (Input.Map z (delta% d.1) (delta% d.3)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) × Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Input.Map z (delta% d.1) B) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) (fun ρ => Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)
    (Input.shapes z) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% ρ.2)) (Input.Ore z (delta% d.1))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% B.1)) (delta% d.src.1)) (delta% d.2)) (delta% d.trap.1)) (delta% d.4)) (delta% d.5)) (Raw z B.val) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Input.shapes z
       have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q59 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage d.src.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ d.src.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q57 := (fun (q11 : Reidx q4.stage)
         (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage d.batch q12) => have q55 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run
         (q14.run i)))).g) (q16 : Rep q14.stage d.trap.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
         (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q17 :); have q54 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run
         (q14.run (q19.run i))))).g) (q21 : Rep q19.stage B.val q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
         (fun i => q2 (q4.run (q11.run (q14.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q22 :); have q24 := (Rep.reidx (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ q5 q6 q11) q14) q19 :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ d.src.val _ (fun i => q5 (q11.run (q14.run (q19.run i)))) q23 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.1.2.g) q7 _ B.val _ q20 q25 q21 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q26 :); have q52 := (fun (q28 : Reidx q19.stage) (q29 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q11.run
         (q14.run (q19.run (q28.run i))))) (q20 (q28.run i))) (q30 : Rep q28.stage d.out q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q19.run
         (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ q22 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ d.src.val _ (fun i => q5 (q11.run (q14.run (q19.run
         (q28.run i))))) q31 (Rep.reidx q24 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ d.trap.val _ (fun i => q15 (q19.run (q28.run i))) q32 (Rep.reidx (@Rep.reidx _ q7 _ _ q15 q16 q19) q28) :);
         have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q33 :); have q50 := (fun (q35 : Reidx q28.stage) (q36 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q11.run (q14.run (q19.run (q28.run (q35.run i)))))) (q15
         (q19.run (q28.run (q35.run i))))) (q37 : Rep q35.stage d.lock q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q19.run (q28.run (q35.run i)))))))
         (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q28) q35) :); have q39 := (Rep.reidx (@Rep.reidx _ q7 _ B.val q20 q21 q28) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.2.g) q7 _ B.val _ (fun i => q20 (q28.run (q35.run i))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ d.src.val _ (fun i => q5 (q11.run (q14.run (q19.run (q28.run (q35.run i)))))) q40
         (@Rep.reidx _ q7 _ _ _ (Rep.reidx q24 q28) q35) :); have q42 := (Rep.reidx (@Rep.reidx _ _ _ d.batch _ (@Rep.reidx _ _ _ d.batch _ (@Rep.reidx _ _ _ d.batch q12 q13 q14) q19) q28) q35 :); have q43 := (Transfer.Prog.models_push _
         (fun ρ => Bundle ρ.1.1.2.C ρ.2) (Input.Ore z d.src) _ d.batch _ (fun i => q12 (q14.run (q19.run (q28.run (q35.run i))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q7 _ d.trap.val _ (fun i =>
         q15 (q19.run (q28.run (q35.run i)))) q43 (@Rep.reidx _ q7 _ _ _ (Rep.reidx (@Rep.reidx _ q7 _ _ q15 q16 q19) q28) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.2)
         (Input.Map z d.src B) _ d.out _ (fun i => q29 (q35.run i)) q44 (@Rep.reidx _ _ _ d.out q29 q30 q35) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2)
         (Input.Map z d.src d.trap) _ d.lock _ q36 q45 q37 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ B.val _ (fun i => q20 (q28.run (q35.run i))) q38 q39 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Dye ρ.1.2 ρ.2) _ _ q47 :); have q49 := (@Transfer.Prog.fits q35.stage
         ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) × Shape ρ.1.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2) (fun ρ =>
         Dye ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2) (fun ρ => { src := ρ.1.1.1.1.2, batch := ρ.1.1.1.2, trap := ρ.1.1.2, out := ρ.1.2, lock := ρ.2 }) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) × Shape ρ.1.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.1.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z d.src d.trap)
         (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) × Shape ρ.1.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.2) (Input.Map z d.src B) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
         Bundle ρ.1.1.2.C ρ.2) (Input.Ore z d.src) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) B.val) d.src.val) d.batch) d.trap.val) d.out) d.lock) (Raw z B.val) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q19.run (q28.run
         (q35.run i))))))⟩, q20 (q28.run (q35.run i))⟩, q5 (q11.run (q14.run (q19.run (q28.run (q35.run i)))))⟩, q12 (q14.run (q19.run (q28.run (q35.run i))))⟩, q15 (q19.run (q28.run (q35.run i)))⟩, q29 (q35.run i)⟩, q36 i⟩) q46 q48 :);
         (Transfer.doneBase q35.stage _ q49 :) :); (Transfer.discharge _ _ (Input.Map z d.src d.trap) _ _ q34 q50 :) :); (Transfer.discharge _ _ (Input.Map z d.src B) _ _ q27 q52 :) :); (Transfer.discharge _ _ q7 _ _ q18 q54 :) :);
         (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q55 :) :);
         (Transfer.discharge _ _ (Input.Ore z d.src) _ _ q10 q57 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q61 :)
       exact Transfer.doneClose _ _ q63))

instance : Law (r.Paint B)
    ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
      ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))) :=
  Law.pull (β := (Σ src : z.Reg, Σ _ : z.Ore src, Σ trap : z.Reg, z.Map src B × z.Map src trap))
    (fun d => ⟨d.src,d.batch,d.trap,d.out,d.lock⟩)

instance : AllLegal (r.Paint B) :=
  ⟨fun d i => ⟨legal_all d.src i,legal_all d.batch i,legal_all d.trap i,
               legal_all d.out i,legal_all d.lock i⟩⟩

theorem legal_mk : Legal (@Paint.mk z r) := by
  exact legal_fun fun T B hB => plot_fun fun J1 r1 a ha => plot_fun fun J2 r2 x hx => plot_fun fun J3 r3 C hC => plot_fun fun J4 r4 f hf => plot_fun fun J5 r5 g hg => plot_fun fun J6 r6 ok ho => plot_fun fun J7 r7 fine hfi =>
    ⟨((((((ha.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7), (((((hx.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7), ((((hC.reindex r4).reindex r5).reindex r6).reindex r7), (((hf.reindex r5).reindex r6).reindex r7), ((hg.reindex r6).reindex r7)⟩

theorem legal_src : Legal (@src z r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Input.Reg z), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Paint r (x i)), Plot x_1 → Plot fun i => (x_1 i).src from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => h J_1
    (fun j => x (ieval r_2 j)) (Plot.reindex a r_2) x_1 a_1
  refine fun T B hB d h => (?_ : Plot fun i => (d i).src); exact h.1

theorem legal_batch : Legal (@batch z r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Input.Reg z), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Paint r (x i)), Plot x_1 → Plot fun i => (x_1 i).batch from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => h J_1
    (fun j => x (ieval r_2 j)) (Plot.reindex a r_2) x_1 a_1
  refine fun T B hB d h => (?_ : Plot fun i => (d i).batch); exact h.2.1

theorem legal_trap : Legal (@trap z r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Input.Reg z), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Paint r (x i)), Plot x_1 → Plot fun i => (x_1 i).trap from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => h J_1
    (fun j => x (ieval r_2 j)) (Plot.reindex a r_2) x_1 a_1
  refine fun T B hB d h => (?_ : Plot fun i => (d i).trap); exact h.2.2.1

theorem legal_out : Legal (@out z r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Input.Reg z), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Paint r (x i)), Plot x_1 → Plot fun i => (x_1 i).out from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => h J_1
    (fun j => x (ieval r_2 j)) (Plot.reindex a r_2) x_1 a_1
  refine fun T B hB d h => (?_ : Plot fun i => (d i).out); exact h.2.2.2.1

theorem legal_lock : Legal (@lock z r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Input.Reg z), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Paint r (x i)), Plot x_1 → Plot fun i => (x_1 i).lock from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => h J_1
    (fun j => x (ieval r_2 j)) (Plot.reindex a r_2) x_1 a_1
  refine fun T B hB d h => (?_ : Plot fun i => (d i).lock); exact h.2.2.2.2

theorem legal_raw : Legal (@raw z r) := by unfold raw; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Transfer.Prog.plot_read
                                             ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) × Shape ρ.1.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2)
                                             (fun ρ => Dye ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2) (fun ρ => { src := ρ.1.1.1.1.2, batch := ρ.1.1.1.2, trap := ρ.1.1.2, out := ρ.1.2, lock := ρ.2 }) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) × Shape ρ.1.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.1.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) × Shape ρ.1.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.1.2.g) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
  Bundle ρ.1.1.2.C ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_1) (plot_val (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (plot_val (Plot.app (Plot.app (legal_src J_1)
  (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (legal_batch J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (plot_val
  (Plot.app (Plot.app (legal_trap J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (legal_out J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1)
  (plot_id J_1)))) a_1)) (Plot.app (Plot.app (legal_lock J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1))

/-- Zone realized by this recipe. -/
def read (d : r.Paint B) (m : Mill z) : m.C.Zone B :=
  ((m.useOre d.batch d.fine).ker d.lock).image d.out

theorem legal_read (m : Mill z) : Legal (fun B (d : r.Paint B) => d.read m) := by
  unfold read; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J_1) (Plot.app (Plot.app (legal_src J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
    (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_ker J_1) (Plot.app (Plot.app (legal_src J_1)
    (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (legal_trap J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app
    (Plot.app (Plot.app (Mill.legal_useOre m J_1) (Plot.app (Plot.app (legal_src J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (legal_batch J_1) (Plot.app
    (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (plot_proof fun i => (x_1 i).fine))) (Plot.app (Plot.app (legal_lock J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1)
    (plot_id J_1)))) a_1))) (Plot.app (Plot.app (legal_out J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)

end Paint

set_option maxHeartbeats 4000000 in
/-- Prediction contract: on raw PP data even globally (not just as a legal function). -/
def Prediction (m : Mill z) (r : Pool z) : Prop :=
  ∃ p : (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))),
    ∀ (B : z.Reg) (d : r.Paint B),
      let a : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) × Shape (delta% (delta% ρ.1).2).g) × Shape
        (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% ρ.2)) × Shape (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2)
        (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => ℝ) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)
        (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) { src := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2), batch := (delta% (delta% (delta% (delta% ρ.1).1).1).2), trap := (delta% (delta% (delta% ρ.1).1).2), out := (delta% (delta% ρ.1).2), lock := (delta% ρ.2) })
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
        (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% ρ.2)) × Shape (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))
        (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (Input.Map z (delta% d.1) (delta% d.3)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape
        (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% ρ.2)) × Shape
        (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Input.Map z (delta% d.1) B) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
        (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% ρ.2)) (fun ρ => Shape (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape
        (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% ρ.2)) (Input.Ore z (delta% d.1))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ((B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ)) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        (B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ) (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (B : Shape (delta% ρ.2).g) → Dye (delta% ρ.2) B → ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty (delta% z.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) p) (delta% B.1)) (delta% d.src.1)) (delta% d.2)) (delta% d.trap.1)) (delta% d.4))
        (delta% d.5)) (fixed ℝ) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         let q7 := Input.shapes z
                         have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q63 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                           (q6 : Rep q4.stage B.val q5) => have q61 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage d.src.val q9) =>
                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                           have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ d.src.val _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :); have q59 := (fun
                           (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q8.run (q14.run i)))).C (q9 (q14.run i))) (q16 : Rep q14.stage d.batch q15) => have q57 := (fun (q17 : Reidx q14.stage)
                           (q18 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run (q14.run (q17.run i))))).g) (q19 : Rep q17.stage d.trap.val q18) => have q20 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q17 :);
                           have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q20 :);
                           have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ d.src.val _ (fun i => q9 (q14.run (q17.run i))) q21 (Rep.reidx (@Rep.reidx _ q7 _ _ q9 q10 q14) q17) :);
                           have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ (fun i => q5 (q8.run (q14.run (q17.run i)))) q22 (@Rep.reidx _ q7 _ B.val _ (@Rep.reidx _ q7 _ B.val _
                           (@Rep.reidx _ q7 _ B.val q5 q6 q8) q14) q17) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q23 :); have q55 := (fun (q25 : Reidx q17.stage)
                           (q26 : (i : ShelfModel.Sample) → Shape.Hom (q9 (q14.run (q17.run (q25.run i)))) (q5 (q8.run (q14.run (q17.run (q25.run i)))))) (q27 : Rep q25.stage d.out q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                           Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q17.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ z.f _ q20 q25) :); have q29 := (Rep.reidx (Rep.reidx
                           (@Rep.reidx _ q7 _ _ q9 q10 q14) q17) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ d.src.val _ (fun i => q9 (q14.run (q17.run (q25.run i)))) q28 q29 :);
                           have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ d.trap.val _ (fun i => q18 (q25.run i)) q30 (Rep.reidx q19 q25) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           Shape.Hom ρ.1.2 ρ.2) _ _ q31 :); have q43 := (Rep.reidx (@Rep.reidx _ q7 _ B.val _ (@Rep.reidx _ q7 _ B.val _ (@Rep.reidx _ q7 _ B.val q5 q6 q8) q14) q17) q25 :); have q53 := (fun (q33 : Reidx q25.stage)
                           (q34 : (i : ShelfModel.Sample) → Shape.Hom (q9 (q14.run (q17.run (q25.run (q33.run i))))) (q18 (q25.run (q33.run i)))) (q35 : Rep q33.stage d.lock q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                           (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q17.run (q25.run (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q20 q25) q33) :);
                           have q37 := (Transfer.Prog.rep_readType _ (fun ρ => (B : Shape ρ.2.g) → Dye ρ.2 B → ℝ) _ _ q36 :); have q52 := (fun (q38 : Reidx q33.stage) (q39 : (i : ShelfModel.Sample) → (B : Shape (q2 (q4.run (q8.run (q14.run
                           (q17.run (q25.run (q33.run (q38.run i)))))))).g) → Dye (q2 (q4.run (q8.run (q14.run (q17.run (q25.run (q33.run (q38.run i)))))))) B → ℝ) (q40 : Rep q38.stage p q39) => have q41 := (Transfer.Prog.models_push _
                           (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q17.run (q25.run (q33.run (q38.run i)))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
                           (@Rep.reidx _ _ _ z.f _ q20 q25) q33) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => (B : Shape ρ.2.g) → Dye ρ.2 B → ℝ) (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ =>
                           (B : Shape ρ.2.g) → Dye ρ.2 B → ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)) _ p _ q39 q41 q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                           Shape ρ.1.2.g) q7 _ B.val _ (fun i => q5 (q8.run (q14.run (q17.run (q25.run (q33.run (q38.run i))))))) q42 (Rep.reidx (Rep.reidx q43 q33) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                           Shape ρ.1.1.2.g) q7 _ d.src.val _ (fun i => q9 (q14.run (q17.run (q25.run (q33.run (q38.run i)))))) q44 (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q29 q33) q38) :); have q46 := (Rep.reidx
                           (@Rep.reidx _ _ _ d.batch _ (@Rep.reidx _ _ _ d.batch _ (@Rep.reidx _ _ _ d.batch q15 q16 q17) q25) q33) q38 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.2)
                           (Input.Ore z d.src) _ d.batch _ (fun i => q15 (q17.run (q25.run (q33.run (q38.run i))))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.1.2.g) q7 _ d.trap.val _ (fun i => q18 (q25.run
                           (q33.run (q38.run i)))) q47 (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (Rep.reidx q19 q25) q33) q38) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.2)
                           (Input.Map z d.src B) _ d.out _ (fun i => q26 (q33.run (q38.run i))) q48 (@Rep.reidx _ _ _ d.out _ (@Rep.reidx _ _ _ d.out q26 q27 q33) q38) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                           Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z d.src d.trap) _ d.lock _ (fun i => q34 (q38.run i)) q49 (@Rep.reidx _ _ _ d.lock q34 q35 q38) :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                           ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 { src := ρ.1.1.1.1.2, batch := ρ.1.1.1.2, trap := ρ.1.1.2, out := ρ.1.2, lock := ρ.2 }) _ (fixed ℝ) _ q50 (@Transfer.tr_std q38.stage Type ℝ) :);
                           (Transfer.doneBase q38.stage _ q51 :) :); (Transfer.discharge _ _ _ _ _ q37 q52 :) :); (Transfer.discharge _ _ (Input.Map z d.src d.trap) _ _ q32 q53 :) :); (Transfer.discharge _ _
                           (Input.Map z d.src B) _ _ q24 q55 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                           (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q8) q14))) q57 :) :); (Transfer.discharge _ _ (Input.Ore z d.src) _ _ q13 q59 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q61 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                           (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q65 :)
                         exact Transfer.doneClose _ _ q67))
      z.G.Mod a ∧
      m.ht (d.read m) ≤ z.G.res a ∧ z.G.res a ≤ (1+m.δ) * m.ht (d.read m)

end Pool

end OAI.NumberTheory.EllipticRank.Flux
