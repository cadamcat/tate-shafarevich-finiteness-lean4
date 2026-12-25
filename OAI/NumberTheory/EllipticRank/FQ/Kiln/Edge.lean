-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Pair

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

section Abstract
open HX HX.Knobs
variable {G : Scale} {S : Sig G} {C : HX G S} {a b : S.Wire}

/-- `(x,y) ↦ x - f y`. -/
def delta (f : S.Arr b a) : S.Arr (prod a b) a :=
  fst _ _ - f.comp (snd _ _)

theorem image_delta (U : C.Zone a) (V : C.Zone b) (f : S.Arr b a) :
    (U.prod V).image (delta f) = U ⊔ V.image f := by
  ext
  simp [delta,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,Pin.exists_pair]
  constructor
  · rintro ⟨x,y,⟨u,v⟩,rfl⟩
    exact ⟨x,u,-y,V.neg_mem v,by simp [sub_eq_add_neg]⟩
  · rintro ⟨x,u,y,v,rfl⟩
    exact ⟨x,-y,⟨u,V.neg_mem v⟩,by simp⟩

theorem sup_dim_test {U V : C.Zone a} :
    (U ⊔ V).dim ≤ U.dim ↔ V ≤ U :=
  ⟨fun h => sup_eq_left.mp (Zone.eq_of_le_of_dim_ge le_sup_left h).symm,
    fun h => by rw [sup_eq_left.mpr h]⟩

end Abstract

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch
variable (x : Batch a) (y : Batch b)

def fringe (f : z.sig.Arr b a) : Scan (x.pair y).stage :=
  (x.pair y).scan (delta f)

set_option maxHeartbeats 4000000 in
/-- Extract y slots. -/
def Project (f : z.sig.Arr a b) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (Catalog.tokens
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) (delta% ρ.2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Ctx.Project (Bundle.ctx (delta% (delta% (delta% (delta% ρ.1).1).1).2))
    (Bundle.ctx (delta% (delta% ρ.1).2)) (DFunLike.coe (liftHom (delta% ρ.2)))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C)
    (delta% ρ.2)) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) (delta% ρ.2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% ρ.1).2)) (Input.Map z a b) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Shape
    (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) (delta% ρ.2)) (batches b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle
    (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens
    (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) (delta% a.1)) x) (delta% b.1)) y) f)

variable {x y} (ω : Oracle.Eye)

/-- Length of sum by difference read. -/
theorem fringe_record (v : Mode z) (h : x.Ready) (k : y.Ready) (f : z.sig.Arr b a) :
    Record ω ((x.fringe y f).tap v (span v))
      (x.pane ω v h ⊔ (y.pane ω v k).image f).dim := by
  rw [← image_delta,← pane_pair]
  exact image_record ..

theorem fringe_sale (h : x.Ready) (k : y.Ready) (f : z.sig.Arr b a) :
    Record ω (x.fringe y f).one (x.sale ω h ⊔ (y.sale ω k).image f).dim := by
  simpa only [span_cold] using! fringe_record ω (cold z) h k f

def diffRead (x t : Batch a) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% (delta% ρ.1).2))
    (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.diff ((delta% (delta% (delta% (delta% ρ.1).1).1).2).reader.table w) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% (delta% ρ.1).2)) (batches a) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) t) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q28 := (fun
         (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
         (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q10.stage)
         (q17 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run (q16.run i)))).C) (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage t q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
         (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
         (batches a) _ x _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ t _ q17 q21 q18 :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type Oracle.World) :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q23 (@Transfer.tr_std q16.stage Type ℝ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
         have q26 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.diff (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q22 q25 :); (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _
         (batches a) _ _ q15 q27 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q28 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
       exact Transfer.doneClose _ _ q33))

set_option maxHeartbeats 4000000 in
theorem diff_reads (h : x.Ready) {t : Batch a} (k : t.Ready) :
    Reads z ω (x.diffRead t) (x.sale ω h ⊔ t.sale ω k).dim := by
  have r := (fringe_sale ω h k (HX.Knobs.id _)).reads
  rwa [HX.Zone.image_id, show (x.fringe t (HX.Knobs.id _)).one.reader = x.diffRead t
    from by (suffices q0 : ∀ (capture : Frame), ∀ (x10 : Shape capture.g), ∀ {x11 : Bundle (Catalog.tokens capture.C) x10}, ∀ {x12 : Bundle (Catalog.tokens capture.C) x10}, @Eq (Oracle.World → ℝ) (fun (w : Oracle.World) => @Db.fare
               (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx (Bundle.prod x11 x12)) capture.K (capture.reader.table w) none (@Tape.tap (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym
               (Catalog.tokens capture.C)) (Clock.ports capture.K none) (Bundle.ctx (Bundle.prod x11 x12)) 1 (@Shot.Dest ((Bundle.ctx (Bundle.prod x11 x12)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x11 x12)).Ω) (Shape.Label x10)
               (@DFunLike.coe (@AddMonoidHom (Shape.Label (Shape.prod x10 x10)) (Shape.Label x10) (@AddZeroClass.toAddZero (Shape.Label (Shape.prod x10 x10)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x10 x10).Sig) (fun i =>
               (Shape.prod x10 x10).add.toAddZeroClass))) _) (Shape.Label (Shape.prod x10 x10)) (fun x => Shape.Label x10) _ (@liftHom capture.g (Shape.prod x10 x10) x10 (@HSub.hSub (Shape.Hom (Shape.prod x10 x10) x10) (Shape.Hom
               (Shape.prod x10 x10) x10) (Shape.Hom (Shape.prod x10 x10) x10) _ (LinearMap.fst (Grid.𝕜 capture.g) x10.Sig x10.Sig) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g)
               ((Shape.prod x10 x10).Sig) x10.Sig x10.Sig _ _ _ ((Shape.prod x10 x10).add.toAddCommMonoid) _ _ ((Shape.prod x10 x10).mod) x10.mod x10.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id
               (Grid.𝕜 capture.g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x10 x10⟩, x10⟩, x10⟩, LinearMap.id⟩, LinearMap.snd (Grid.𝕜 capture.g) x10.Sig x10.Sig⟩) LinearMap.id (LinearMap.snd
               (Grid.𝕜 capture.g) x10.Sig x10.Sig))))))) (@Shot.fn ((Bundle.ctx (Bundle.prod x11 x12)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x11 x12)).Ω) (Shape.Label x10) (@DFunLike.coe (@AddMonoidHom (Shape.Label (Shape.prod x10 x10))
               (Shape.Label x10) (@AddZeroClass.toAddZero (Shape.Label (Shape.prod x10 x10)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x10 x10).Sig) (fun i => (Shape.prod x10 x10).add.toAddZeroClass))) _) (Shape.Label
               (Shape.prod x10 x10)) (fun x => Shape.Label x10) _ (@liftHom capture.g (Shape.prod x10 x10) x10 (@HSub.hSub (Shape.Hom (Shape.prod x10 x10) x10) (Shape.Hom (Shape.prod x10 x10) x10) (Shape.Hom (Shape.prod x10 x10) x10) _
               (LinearMap.fst (Grid.𝕜 capture.g) x10.Sig x10.Sig) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x10 x10).Sig) x10.Sig x10.Sig _ _ _ ((Shape.prod x10 x10).add.toAddCommMonoid) _ _
               ((Shape.prod x10 x10).mod) x10.mod x10.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2
               ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x10 x10⟩, x10⟩, x10⟩, LinearMap.id⟩, LinearMap.snd (Grid.𝕜 capture.g) x10.Sig x10.Sig⟩) LinearMap.id (LinearMap.snd (Grid.𝕜 capture.g) x10.Sig x10.Sig))))))))) (fun w => Db.diff
               (capture.reader.table w) x11 x12) from (by
                set_option backward.isDefEq.respectTransparency false in
                let q7 := Input.shapes z
                let q14 := batches a
                let q21 : (Input.Reg z) := prod a a
                let q22 := stage (pair x t)
                let q23 := Scan.one (fringe x t (HX.Knobs.id a))
                have q40 := @Scan.tap._proof_1 z q22 (fringe x t (HX.Knobs.id a)) (cold z) 1
                have q41 := @scan._proof_1 z q21 (pair x t) a (delta (HX.Knobs.id a))
                have q42 := Input.instSubElMap._proof_1 z q21 a (fst a a) (Arr.comp (HX.Knobs.id a) (snd a a))
                let q44 := Input.Map z q21 a
                have q47 := @Input.knobs._proof_3 z q21 a a (HX.Knobs.id a) (snd a a)
                have q95 := fun (q62 : ShelfModel.Stage) => have q93 := (fun (q63 : ShelfModel.Sample → Frame) (q64 : Rep q62 z.f q63) => have q91 := (fun (q65 : Reidx q62) (q66 : (i : ShelfModel.Sample) → Shape (q63 (q65.run i)).g)
                  (q67 : Rep q65.stage a.val q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q63 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q64 q65) :);
                  have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q66 q68 q67 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q69 :); have q90 := (fun
                  (q71 : Reidx q65.stage) (q72 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q63 (q65.run (q71.run i))).C) (q66 (q71.run i))) (q73 : Rep q71.stage x q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                  (fixed Frame) _ z.f _ (fun i => q63 (q65.run (q71.run i))) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx (Rep.reidx q64 q65) q71) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _
                  (fun i => q66 (q71.run i)) q74 (@Rep.reidx _ q7 _ a.val q66 q67 q71) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q75 :); have q89 := (fun (q77 : Reidx q71.stage)
                  (q78 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q63 (q65.run (q71.run (q77.run i)))).C) (q66 (q71.run (q77.run i)))) (q79 : Rep q77.stage t q78) => have q80 := (Rep.reidx (Rep.reidx
                  (Rep.reidx q64 q65) q71) q77 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q63 (q65.run (q71.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) q80 :);
                  have q82 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q66 (q71.run (q77.run i))) q81 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q66 q67 q71) q77) :);
                  have q83 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q14 _ x _ (fun i => q72 (q77.run i)) q82 (Rep.reidx q73 q77) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                  (Catalog.tokens ρ.1.1.2.C) ρ.1.2) q14 _ t _ q78 q83 q79 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
                  (@Transfer.Prog.models_empty q77.stage) (@Transfer.tr_std q77.stage Type Oracle.World) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q85
                  (@Transfer.tr_std q77.stage Type ℝ) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.diff
                  (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q84 q87 :); (Transfer.doneBase q77.stage _ q88 :) :); (Transfer.discharge _ _ q14 _ _ q76 q89 :) :); (Transfer.discharge _ _ q14 _ _ q70 q90 :) :);
                  (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q62 _ _ _ _ (@Transfer.Prog.models_push q62 (PUnit.{1}) _ _ _ z.f _ q63 (@Transfer.Prog.models_empty q62) q64)) q91 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 2) Frame) q93 :)
                have q108 := fun (q1 : ShelfModel.Stage) => have q106 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q104 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                  (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                  have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q9 :); have q103 := (fun
                  (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run i))).C) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                  (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i =>
                  q5 (q11.run i)) q15 (@Rep.reidx _ q7 _ a.val q5 q6 q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q16 :); have q102 := (fun (q18 : Reidx q11.stage)
                  (q19 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run (q18.run i)))).C) (q5 (q11.run (q18.run i)))) (q20 : Rep q18.stage t q19) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                  (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                  Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run i))) q24 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q18) :); have q26 := (Rep.reidx (@Rep.reidx _ q7 _ a.val q5 q6 q11) q18 :);
                  have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run i))) q25 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                  (Input.pairShape._proof_1 z a.val a.val) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q21.val _ (fun i => Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))) q24 q28 :);
                  have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run i))) q24 q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5
                  (q11.run (q18.run i))) q30 q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) q14 _ x _ (fun i => q12 (q18.run i)) q31 (Rep.reidx q13 q18) :);
                  have q33 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) q14 _ t _ q19 q32 q20 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z a a x t) _ q33 :);
                  have q35 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                  Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21.val) (pair x t) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Shape.prod (q5 (q11.run (q18.run i)))
                  (q5 (q11.run (q18.run i)))⟩) (fun i => Bundle.prod (q12 (q18.run i)) (q19 i)) q29 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q21 (pair x t)) _ q35 :);
                  have q37 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                  (fixed Frame) Transfer.Prog.empty z.f) q22 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩) (fun i => Bundle.ctx (Bundle.prod (q12 (q18.run i)) (q19 i))) q24 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                  (cold._proof_1 z) _ q24 :); have q39 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q22) (cold z) (fun i => ⟨⟨PUnit.unit, q2
                  (q4.run (q11.run (q18.run i)))⟩, Bundle.ctx (Bundle.prod (q12 (q18.run i)) (q19 i))⟩) (fun i => none) q37 q38 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z a a) _ q31 :);
                  have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run i))) q29 q26 :); have q46 := (@Transfer.Prog.models_push q18.stage
                  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21.val) a.val) (fst a a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run
                  (q18.run i)))⟩, Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))⟩, q5 (q11.run (q18.run i))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5
                  (q11.run (q18.run i))).Sig) q45 q43 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q30 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ a.val _ (fun i => q5
                  (q11.run (q18.run i))) q45 q26 :); have q50 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2)
                  (Input.Map z a a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                  Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21.val) a.val) a.val) (HX.Knobs.id a)
                  (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))⟩, q5 (q11.run (q18.run i))⟩, q5 (q11.run (q18.run i))⟩) (fun i => LinearMap.id) q49 q48 :);
                  have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a a) _ q31 :); have q52 := (@Transfer.Prog.models_push q18.stage
                  ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q44 (Transfer.Prog.push
                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a a) (Transfer.Prog.push
                  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
                  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21.val) a.val) a.val) (HX.Knobs.id a)) (snd a a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
                  (q4.run (q11.run (q18.run i)))⟩, Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))⟩, q5 (q11.run (q18.run i))⟩, q5 (q11.run (q18.run i))⟩, LinearMap.id⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q11.run
                  (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run (q18.run i))).Sig) q50 q51 :); have q53 := (@Transfer.Prog.models_push q18.stage
                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q44 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
                  (fun ρ => Shape.Hom ρ.1.2 ρ.2) q44 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21.val) a.val) (fst a a)) (Arr.comp (HX.Knobs.id a) (snd a a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Shape.prod
                  (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))⟩, q5 (q11.run (q18.run i))⟩, LinearMap.fst (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run (q18.run i))).Sig⟩) (fun i =>
                  LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run (q18.run i))).Sig) q46 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q52) :);
                  have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run i))) q35 q26 :); have q55 := (@Transfer.Prog.models_push q18.stage
                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q44 (Transfer.Prog.push
                  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                  (Catalog.tokens ρ.1.2.C) ρ.2) (batches q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q21.val)
                  (pair x t)) a.val) (delta (HX.Knobs.id a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))⟩, Bundle.prod (q12 (q18.run i)) (q19 i)⟩, q5
                  (q11.run (q18.run i))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run (q18.run i))).Sig - LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q11.run
                  (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run (q18.run i))).Sig) q54 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q53) :); have q56 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
                  Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩) (fun i => none) q24 q38 :);
                  have q57 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                  Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) q22 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, none⟩) (fun i => Bundle.ctx
                  (Bundle.prod (q12 (q18.run i)) (q19 i))) q56 q36 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q18.stage ℝ 1) :);
                  have q59 := (@Transfer.Prog.models_push q18.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q22) (Transfer.Prog.push
                  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
                  (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
                  (cold z)) q22) 1) (fringe x t (HX.Knobs.id a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, none⟩, Bundle.ctx (Bundle.prod (q12 (q18.run i)) (q19 i))⟩, 1⟩) (fun i =>
                  { Dest := Shape.Label (q5 (q11.run (q18.run i))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run
                  (q18.run i))).Sig - LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))).Sig (q5 (q11.run (q18.run i))).Sig)) }) q58 (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q55) :);
                  have q60 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q22 (cold z))
                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
                  (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q22) (cold z)) q23 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run i)))⟩, Bundle.ctx
                  (Bundle.prod (q12 (q18.run i)) (q19 i))⟩, none⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q11.run (q18.run i)))).C)) (Bundle.ctx (Bundle.prod (q12 (q18.run i)) (q19 i)))
                  (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := (Bundle.ctx (Bundle.prod (q12 (q18.run i)) (q19 i))).Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q11.run
                  (q18.run i)))).C))) { Dest := Shape.Label (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q11.run (q18.run i)))).g) (Shape.prod (q5
                                          (q11.run (q18.run i))) (q5 (q11.run (q18.run i))))) => Shape.Label (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run
                  (q11.run (q18.run i)))).g) (Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))) (q5 (q11.run (q18.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q11.run
                  (q18.run i)))).g) (q5 (q11.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))))) (LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (Shape.Sig
                  (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))))))) })
                  (Shot.fn { Dest := Shape.Label (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))), fn := DFunLike.coe (β := fun (x : Shape.Label (g := (q2 (q4.run (q11.run (q18.run i)))).g) (Shape.prod (q5 (q11.run
                               (q18.run i))) (q5 (q11.run (q18.run i))))) => Shape.Label (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i)))) (liftHom (HSub.hSub (α := Shape.Hom (g := (q2 (q4.run (q11.run
                  (q18.run i)))).g) (Shape.prod (q5 (q11.run (q18.run i))) (q5 (q11.run (q18.run i)))) (q5 (q11.run (q18.run i)))) (LinearMap.fst (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (Shape.Sig (g := (q2 (q4.run (q11.run
                  (q18.run i)))).g) (q5 (q11.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))))) (LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q4.run (q11.run (q18.run i)))).g) (Shape.Sig
                  (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i)))) (Shape.Sig (g := (q2 (q4.run (q11.run (q18.run i)))).g) (q5 (q11.run (q18.run i))))))) })) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q59) :);
                  have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q22 (cold z) q23) _ q60 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _
                  (@Transfer.Prog.models_push _ _ _ q14 _ t _ q19 (@Transfer.Prog.models_push _ _ _ q14 _ x _ _ q30 (Rep.reidx q13 q18)) q20) :); have q97 := (Transfer.tr_eq _ _ (Reel.reader q23) (diffRead x t) _ _ q61 q96 :);
                  have q100 := (fun (q98 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run (q18.run q98)))) (q5 (q11.run (q18.run q98))) (q12 (q18.run q98)) (q19 q98) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q97 q100) :) :);
                  (Transfer.discharge _ _ q14 _ _ q17 q102 :) :); (Transfer.discharge _ _ q14 _ _ q10 q103 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                  (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q106 :)
                exact Transfer.doneClose _ _ q108); clear x diff_reads h t k r; intro capture capture x t); rfl] at r

/-- Local hot pane transports arrows that respect cold panes. -/
theorem vectors (h : x.Ready) (k : y.Ready) (f : z.sig.Arr a b)
    (le : (x.sale ω h).image f ≤ y.sale ω k) (v : Mode z) :
    (x.pane ω v h).image f ≤ y.pane ω v k := by
  rw [← sup_dim_test, ← (fringe_record ω v k h f).fare, pane_dim,
    ← sale_dim ω _ k, ← sup_eq_left.mpr le]
  rw [← (fringe_sale ω k h f).fare]
  exact (y.fringe x f).cool ω (k.pair h) v (span_size v).2 (span_size v).1

theorem pane_le (h : x.Ready) {u : Batch a} (k : u.Ready)
    (le : x.sale ω h ≤ u.sale ω k) (v : Mode z) :
    x.pane ω v h ≤ u.pane ω v k := by
  simpa using vectors ω h k (HX.Knobs.id _) (by simpa) v

theorem pane_eq (h : x.Ready) {u : Batch a} (k : u.Ready)
    (e : x.sale ω h = u.sale ω k) (v : Mode z) :
    x.pane ω v h = u.pane ω v k :=
  le_antisymm (pane_le ω h k e.le v) (pane_le ω k h e.ge v)

variable {f : z.sig.Arr a b}

theorem Project.ready (p : x.Project y f) (h : x.Ready) : y.Ready :=
  h.project (by (suffices q0 : ∀ (capture : Frame)
                   (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} (capture_2 : Shape capture.g) {y : Bundle (Catalog.tokens capture.C) capture_2} {f : Shape.Hom capture_1 capture_2}, Ctx.Project
                   (Bundle.ctx x) (Bundle.ctx y) (DFunLike.coe (liftHom f)) → ∃ f, Ctx.Project (Bundle.ctx x) (Bundle.ctx y) f from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q7 := Input.shapes z
                    have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q62 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                      (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q9 :); have q61 := (fun
                      (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run i))).C) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q59 := (fun (q14 : Reidx q11.stage)
                      (q15 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run (q14.run i)))).g) (q16 : Rep q14.stage b.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                      (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q15 q17 q16 :);
                      have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q18 :); have q58 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run
                      (q14.run (q20.run i))))).C) (q15 (q20.run i))) (q22 : Rep q20.stage y q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                      (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _
                      (@Rep.reidx _ q7 _ a.val q5 q6 q11) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run i)))) q24 q25 :);
                      have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run i)) q26 (@Rep.reidx _ q7 _ b.val q15 q16 q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Shape.Hom ρ.1.2 ρ.2) _ _ q27 :); have q56 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q11.run (q14.run (q20.run (q29.run i))))) (q15 (q20.run (q29.run i))))
                      (q31 : Rep q29.stage f q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage)
                      (@Rep.reidx _ _ _ z.f _ q23 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run (q29.run i))))) q32 (Rep.reidx q25 q29) :);
                      have q34 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q14) q20) q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q12
                      (q14.run (q20.run (q29.run i)))) q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run (q29.run i))) q35 (@Rep.reidx _ q7 _ b.val _
                      (@Rep.reidx _ q7 _ b.val q15 q16 q20) q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.2) (batches b) _ y _ (fun i => q21 (q29.run i)) q36
                      (@Rep.reidx _ _ _ y q21 q22 q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ q30 q37 q31 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => Ctx.Project
                      (Bundle.ctx ρ.1.1.1.2) (Bundle.ctx ρ.1.2) (DFunLike.coe (liftHom ρ.2))) _ _ q38 :); have q55 := (fun (q40 : Reidx q29.stage) (q41 : ∀ (i : ShelfModel.Sample), Ctx.Project (Bundle.ctx (q12 (q14.run (q20.run (q29.run
                      (q40.run i)))))) (Bundle.ctx (q21 (q29.run (q40.run i)))) (DFunLike.coe (liftHom (q30 (q40.run i))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run
                      (q14.run (q20.run (q29.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q23 q29) q40) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                      Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run (q29.run (q40.run i)))))) q42 (Rep.reidx (Rep.reidx q25 q29) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                      (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q12 (q14.run (q20.run (q29.run (q40.run i))))) q43 (@Rep.reidx _ _ _ x _ q34 q40) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@stage._proof_1 z a x) _ q44 :); have q46 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                      Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run (q40.run i))))))⟩) (fun i => Bundle.ctx (q12 (q14.run (q20.run (q29.run
                      (q40.run i)))))) q42 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q15 (q20.run (q29.run (q40.run i)))) q42 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _
                      (@Rep.reidx _ q7 _ b.val q15 q16 q20) q29) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) _ y _ (fun i => q21 (q29.run (q40.run i))) q47
                      (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q21 q22 q29) q40) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z b y) _ q48 :); have q50 := (@Transfer.Prog.models_push q40.stage
                      ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
                      (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (stage y) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run
                      (q40.run i))))))⟩, Bundle.ctx (q12 (q14.run (q20.run (q29.run (q40.run i)))))⟩) (fun i => Bundle.ctx (q21 (q29.run (q40.run i)))) q46 q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q50 :); have q53 := (fun (q52 : ShelfModel.Sample) => q0 _ _ _ (q41 q52) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q51 q53) :) :);
                      (Transfer.dischargeProof _ _ _ p _ q39 q55 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q28 q56 :) :); (Transfer.discharge _ _ (batches b) _ _ q19 q58 :) :); (Transfer.discharge _ _ q7 _ _
                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q59 :) :); (Transfer.discharge _ _
                      (batches a) _ _ q10 q61 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q62 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q64 :)
                    exact Transfer.doneClose _ _ q66); clear x y f ready p h; intro capture capture x capture y f p); exact ⟨_,p⟩)

set_option maxHeartbeats 4000000 in
/-- Sublot gives image: compare lengths and length of sum by marginals. -/
theorem Project.image (p : x.Project y f) (h : x.Ready) :
    (x.sale ω h).image f = y.sale ω (p.ready h) := by
  have k := p.ready h
  apply HX.Zone.eq_of_le_of_dim_ge
  · rw [← sup_dim_test]
    apply le_of_eq
    let g := HX.Knobs.id b
    have e := Scan.marginal ω (y.fringe x f) (y.fringe y g) (k.pair h) (by
      (suffices q0 : ∀ (capture : Frame), ∀ (x13 : Shape capture.g), ∀ {x14 : Bundle (Catalog.tokens capture.C) x13}, ∀ (x15 : Shape capture.g), ∀ {x16 : Bundle (Catalog.tokens capture.C) x15}, ∀ {x17 : Shape.Hom x13 x15}, (Ctx.Project
         (Bundle.ctx x14) (Bundle.ctx x16) (DFunLike.coe (liftHom x17))) → @Exists ((Bundle.ctx (Bundle.prod x16 x14)).Ω → (Bundle.ctx (Bundle.prod x16 x16)).Ω) (fun (x19 : (Bundle.ctx (Bundle.prod x16 x14)).Ω → (Bundle.ctx
         (Bundle.prod x16 x16)).Ω) => @And (Ctx.Project (Bundle.ctx (Bundle.prod x16 x14)) (Bundle.ctx (Bundle.prod x16 x16)) x19) (∀ (x20 : (Bundle.ctx (Bundle.prod x16 x14)).Ω), ∀ (x21 : (Bundle.ctx (Bundle.prod x16 x14)).Ω), @Iff (@Eq
         (@Shot.Dest ((Bundle.ctx (Bundle.prod x16 x14)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x16 x14)).Ω) (Shape.Label x15) (@DFunLike.coe (@AddMonoidHom (Shape.Label (Shape.prod x15 x13)) (Shape.Label x15) (@AddZeroClass.toAddZero
         (Shape.Label (Shape.prod x15 x13)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x15 x13).Sig) (fun i => (Shape.prod x15 x13).add.toAddZeroClass))) _) (Shape.Label (Shape.prod x15 x13)) (fun x => Shape.Label x15) _
         (@liftHom capture.g (Shape.prod x15 x13) x15 (@HSub.hSub (Shape.Hom (Shape.prod x15 x13) x15) (Shape.Hom (Shape.prod x15 x13) x15) (Shape.Hom (Shape.prod x15 x13) x15) _ (LinearMap.fst (Grid.𝕜 capture.g) x15.Sig x13.Sig)
         (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x15 x13).Sig) x13.Sig x15.Sig _ _ _ ((Shape.prod x15 x13).add.toAddCommMonoid) _ _ ((Shape.prod x15 x13).mod) x13.mod x15.mod (RingHom.id
         (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x15 x13⟩, x13⟩, x15⟩, x17⟩, LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x13.Sig⟩) x17
         (LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x13.Sig))))))) (@Shot.fn ((Bundle.ctx (Bundle.prod x16 x14)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x16 x14)).Ω) (Shape.Label x15) (@DFunLike.coe (@AddMonoidHom (Shape.Label
         (Shape.prod x15 x13)) (Shape.Label x15) (@AddZeroClass.toAddZero (Shape.Label (Shape.prod x15 x13)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x15 x13).Sig) (fun i => (Shape.prod x15 x13).add.toAddZeroClass))) _)
         (Shape.Label (Shape.prod x15 x13)) (fun x => Shape.Label x15) _ (@liftHom capture.g (Shape.prod x15 x13) x15 (@HSub.hSub (Shape.Hom (Shape.prod x15 x13) x15) (Shape.Hom (Shape.prod x15 x13) x15) (Shape.Hom
         (Shape.prod x15 x13) x15) _ (LinearMap.fst (Grid.𝕜 capture.g) x15.Sig x13.Sig) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x15 x13).Sig) x13.Sig x15.Sig _ _ _
         ((Shape.prod x15 x13).add.toAddCommMonoid) _ _ ((Shape.prod x15 x13).mod) x13.mod x15.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2
         ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x15 x13⟩, x13⟩, x15⟩, x17⟩, LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x13.Sig⟩) x17 (LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x13.Sig)))))) x20) (@Shot.fn ((Bundle.ctx (Bundle.prod x16 x14)).Ω)
         (@Shot.mk ((Bundle.ctx (Bundle.prod x16 x14)).Ω) (Shape.Label x15) (@DFunLike.coe (@AddMonoidHom (Shape.Label (Shape.prod x15 x13)) (Shape.Label x15) (@AddZeroClass.toAddZero (Shape.Label (Shape.prod x15 x13))
         (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x15 x13).Sig) (fun i => (Shape.prod x15 x13).add.toAddZeroClass))) _) (Shape.Label (Shape.prod x15 x13)) (fun x => Shape.Label x15) _ (@liftHom capture.g
         (Shape.prod x15 x13) x15 (@HSub.hSub (Shape.Hom (Shape.prod x15 x13) x15) (Shape.Hom (Shape.prod x15 x13) x15) (Shape.Hom (Shape.prod x15 x13) x15) _ (LinearMap.fst (Grid.𝕜 capture.g) x15.Sig x13.Sig) (@LinearMap.comp
         (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x15 x13).Sig) x13.Sig x15.Sig _ _ _ ((Shape.prod x15 x13).add.toAddCommMonoid) _ _ ((Shape.prod x15 x13).mod) x13.mod x15.mod (RingHom.id (Grid.𝕜 capture.g))
         (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x15 x13⟩, x13⟩, x15⟩, x17⟩, LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x13.Sig⟩) x17 (LinearMap.snd
         (Grid.𝕜 capture.g) x15.Sig x13.Sig)))))) x21)) (@Eq (@Shot.Dest ((Bundle.ctx (Bundle.prod x16 x16)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x16 x16)).Ω) (Shape.Label x15) (@DFunLike.coe (@AddMonoidHom (Shape.Label
         (Shape.prod x15 x15)) (Shape.Label x15) (@AddZeroClass.toAddZero (Shape.Label (Shape.prod x15 x15)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x15 x15).Sig) (fun i => (Shape.prod x15 x15).add.toAddZeroClass))) _)
         (Shape.Label (Shape.prod x15 x15)) (fun x => Shape.Label x15) _ (@liftHom capture.g (Shape.prod x15 x15) x15 (@HSub.hSub (Shape.Hom (Shape.prod x15 x15) x15) (Shape.Hom (Shape.prod x15 x15) x15) (Shape.Hom
         (Shape.prod x15 x15) x15) _ (LinearMap.fst (Grid.𝕜 capture.g) x15.Sig x15.Sig) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x15 x15).Sig) x15.Sig x15.Sig _ _ _
         ((Shape.prod x15 x15).add.toAddCommMonoid) _ _ ((Shape.prod x15 x15).mod) x15.mod x15.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2
         ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x15 x15⟩, x15⟩, x15⟩, LinearMap.id⟩, LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x15.Sig⟩) LinearMap.id (LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x15.Sig))))))) (@Shot.fn ((Bundle.ctx
         (Bundle.prod x16 x16)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x16 x16)).Ω) (Shape.Label x15) (@DFunLike.coe (@AddMonoidHom (Shape.Label (Shape.prod x15 x15)) (Shape.Label x15) (@AddZeroClass.toAddZero (Shape.Label
         (Shape.prod x15 x15)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x15 x15).Sig) (fun i => (Shape.prod x15 x15).add.toAddZeroClass))) _) (Shape.Label (Shape.prod x15 x15)) (fun x => Shape.Label x15) _ (@liftHom capture.g
         (Shape.prod x15 x15) x15 (@HSub.hSub (Shape.Hom (Shape.prod x15 x15) x15) (Shape.Hom (Shape.prod x15 x15) x15) (Shape.Hom (Shape.prod x15 x15) x15) _ (LinearMap.fst (Grid.𝕜 capture.g) x15.Sig x15.Sig) (@LinearMap.comp
         (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x15 x15).Sig) x15.Sig x15.Sig _ _ _ ((Shape.prod x15 x15).add.toAddCommMonoid) _ _ ((Shape.prod x15 x15).mod) x15.mod x15.mod (RingHom.id (Grid.𝕜 capture.g))
         (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x15 x15⟩, x15⟩, x15⟩, LinearMap.id⟩, LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x15.Sig⟩) LinearMap.id
         (LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x15.Sig)))))) (x19 x20)) (@Shot.fn ((Bundle.ctx (Bundle.prod x16 x16)).Ω) (@Shot.mk ((Bundle.ctx (Bundle.prod x16 x16)).Ω) (Shape.Label x15) (@DFunLike.coe (@AddMonoidHom (Shape.Label
         (Shape.prod x15 x15)) (Shape.Label x15) (@AddZeroClass.toAddZero (Shape.Label (Shape.prod x15 x15)) (@Pi.addZeroClass capture.g.Rep (fun a => (Shape.prod x15 x15).Sig) (fun i => (Shape.prod x15 x15).add.toAddZeroClass))) _)
         (Shape.Label (Shape.prod x15 x15)) (fun x => Shape.Label x15) _ (@liftHom capture.g (Shape.prod x15 x15) x15 (@HSub.hSub (Shape.Hom (Shape.prod x15 x15) x15) (Shape.Hom (Shape.prod x15 x15) x15) (Shape.Hom
         (Shape.prod x15 x15) x15) _ (LinearMap.fst (Grid.𝕜 capture.g) x15.Sig x15.Sig) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) ((Shape.prod x15 x15).Sig) x15.Sig x15.Sig _ _ _
         ((Shape.prod x15 x15).add.toAddCommMonoid) _ _ ((Shape.prod x15 x15).mod) x15.mod x15.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2
         ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, Shape.prod x15 x15⟩, x15⟩, x15⟩, LinearMap.id⟩, LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x15.Sig⟩) LinearMap.id (LinearMap.snd (Grid.𝕜 capture.g) x15.Sig x15.Sig)))))) (x19 x21))))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Frame
          let q8 := Input.shapes z
          let q43 : (Input.Reg z) := prod b a
          let q56 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
          let q57 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q56 q43.val
          let q60 := stage (pair y x)
          let q62 : (Input.Reg z) := prod b b
          let q63 := pair y y
          let q67 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q56 q62.val
          let q70 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q56 q60
          have q72 := Input.instSubElMap._proof_1 z q43 b (fst b a) (Arr.comp f (snd b a))
          let q75 := Input.Map z q43 b
          let q76 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 q57 b.val
          let q88 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) q70 (stage q63)
          have q90 := Input.instSubElMap._proof_1 z q62 b (fst b b) (Arr.comp g (snd b b))
          let q93 := Input.Map z q62 b
          let q94 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 q67 b.val
          let q98 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 q94 b.val
          have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q119 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
            (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
            (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q118 := (fun (q12 : Reidx q5.stage)
            (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q12.run i))).C) (q6 (q12.run i))) (q14 : Rep q12.stage x q13) => have q116 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → Shape (q2 (q5.run
            (q12.run (q15.run i)))).g) (q17 : Rep q15.stage b.val q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
            (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q19 :); have q115 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q12.run (q15.run (q21.run i))))).C) (q16 (q21.run i)))
            (q23 : Rep q21.stage y q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q15.run
            (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q12) q15) q21 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q15.run (q21.run i)))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run i)) q27
            (@Rep.reidx _ q8 _ b.val q16 q17 q21) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q28 :); have q113 := (fun (q30 : Reidx q21.stage) (q31 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q12.run
            (q15.run (q21.run (q30.run i))))) (q16 (q21.run (q30.run i)))) (q32 : Rep q30.stage f q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q15.run (q21.run (q30.run i))))))
            (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ z.f _ q24 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q15.run (q21.run (q30.run i))))) q33
            (Rep.reidx q26 q30) :); have q35 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q15) q21) q30 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _
            (fun i => q13 (q15.run (q21.run (q30.run i)))) q34 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run i))) q36 (@Rep.reidx _ q8 _ b.val _
            (@Rep.reidx _ q8 _ b.val q16 q17 q21) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.2) (batches b) _ y _ (fun i => q22 (q30.run i)) q37 (@Rep.reidx _ _ _ y q22 q23 q30) :);
            have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ q31 q38 q32 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Ctx.Project (Bundle.ctx ρ.1.1.1.2) (Bundle.ctx ρ.1.2)
            (DFunLike.coe (liftHom ρ.2))) _ _ q39 :); have q112 : (∀ (q41 : Reidx q30.stage), (∀ (i : ShelfModel.Sample), Ctx.Project (Bundle.ctx (q13 (q15.run (q21.run (q30.run (q41.run i)))))) (Bundle.ctx (q22 (q30.run (q41.run i))))
                                                        (DFunLike.coe (liftHom (q31 (q41.run i))))) → Transfer.Need q41.stage ShelfModel.Stage.first (Scan.Marginal (fringe y x f) (fringe y y g))) := (fun (q41 : Reidx q30.stage)
            (q42 : ∀ (i : ShelfModel.Sample), Ctx.Project (Bundle.ctx (q13 (q15.run (q21.run (q30.run (q41.run i)))))) (Bundle.ctx (q22 (q30.run (q41.run i)))) (DFunLike.coe (liftHom (q31 (q41.run i))))) => let q44 := (q41.stage :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))) (@Transfer.Prog.models_empty q44) (@Rep.reidx _ q4 _ z.f _
            (@Rep.reidx _ q4 _ z.f _ q24 q30) q41) :); have q46 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q16 q17 q21) q30) q41 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _
            (fun i => q16 (q21.run (q30.run (q41.run i)))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))) q47
            (@Rep.reidx _ q8 _ a.val _ (Rep.reidx q26 q30) q41) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z b.val a.val) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q8 _ q43.val _ (fun i => Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i))))))) q45 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q45 q46 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q15.run (q21.run (q30.run
            (q41.run i)))))) q51 (Rep.reidx (Rep.reidx q26 q30) q41) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches b) _ y _ (fun i => q22 (q30.run (q41.run i))) q52 (Rep.reidx
            (@Rep.reidx _ _ _ y q22 q23 q30) q41) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q13 (q15.run (q21.run (q30.run (q41.run i))))) q53
            (Rep.reidx q35 q41) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z b a y x) _ q54 :); have q58 := (@Transfer.Prog.models_push q44 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) (batches q43) q57 (pair y x) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q6 (q12.run (q15.run (q21.run
            (q30.run (q41.run i))))))⟩) (fun i => Bundle.prod (q22 (q30.run (q41.run i))) (q13 (q15.run (q21.run (q30.run (q41.run i)))))) q50 q55 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q43
            (pair y x)) _ q58 :); have q61 := (@Transfer.Prog.models_push q44 ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q56 q60 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run
            (q30.run (q41.run i))))))⟩) (fun i => Bundle.ctx (Bundle.prod (q22 (q30.run (q41.run i))) (q13 (q15.run (q21.run (q30.run (q41.run i))))))) q45 q59 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
            (Input.pairShape._proof_1 z b.val b.val) _ (@Transfer.Prog.models_push q44 _ _ q8 _ _ _ _ q47 q46) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ q62.val _ (fun i => Shape.prod (q16 (q21.run (q30.run
            (q41.run i)))) (q16 (q21.run (q30.run (q41.run i))))) q45 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z b b y y) _ (@Transfer.Prog.models_push q44 _ _ _ _ y _ _
            (@Transfer.Prog.models_push q44 _ _ _ _ y _ _ (@Transfer.Prog.models_push q44 _ _ q8 _ b.val _ _ q51 q46) (Rep.reidx (@Rep.reidx _ _ _ y q22 q23 q30) q41)) (Rep.reidx (@Rep.reidx _ _ _ y q22 q23 q30) q41)) :);
            have q68 := (@Transfer.Prog.models_push q44 ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q62) q67 q63 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run
            (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q16 (q21.run (q30.run (q41.run i))))⟩) (fun i => Bundle.prod (q22 (q30.run (q41.run i))) (q22 (q30.run (q41.run i)))) q65 q66 :);
            have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z q62 q63) _ q68 :); have q71 := (@Transfer.Prog.models_push q44 ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) q70 (stage q63) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Bundle.ctx (Bundle.prod (q22 (q30.run (q41.run i))) (q13 (q15.run
            (q21.run (q30.run (q41.run i))))))⟩) (fun i => Bundle.ctx (Bundle.prod (q22 (q30.run (q41.run i))) (q22 (q30.run (q41.run i))))) q61 q69 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z b a) _ q52 :);
            have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q50 q46 :); have q77 := (@Transfer.Prog.models_push q44
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q75 q76 (fst b a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16
            (q21.run (q30.run (q41.run i)))) (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run
            (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig) q74 q73 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z b a) _ q52 :);
            have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))) q50 (Rep.reidx (Rep.reidx q26 q30) q41) :);
            have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q79 q46 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2)
            (Input.Map z a b) _ f _ (fun i => q31 (q41.run i)) q80 (Rep.reidx q32 q41) :); have q82 := (@Transfer.Prog.models_push q44
            ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q43 a) (Transfer.Prog.push
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
            (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 q57 a.val) b.val) f) (snd b a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run
            (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩, q31
            (q41.run i)⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run (q15.run (q21.run (q30.run
            (q41.run i)))))).Sig) q81 q78 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 z q43 a b f (snd b a)) _ q82 :); have q84 := (@Transfer.Prog.models_push q44
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q75 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
            (fun ρ => Shape.Hom ρ.1.2 ρ.2) q75 q76 (fst b a)) (Arr.comp f (snd b a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q6 (q12.run
            (q15.run (q21.run (q30.run (q41.run i))))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩, LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6
            (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig⟩) (fun i => q31 (q41.run i) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6
            (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig) q77 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q58 q46 :);
            have q86 := (@Transfer.Prog.models_push q44 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q75 (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) (batches q43) q57 (pair y x)) b.val) (delta f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q6
            (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Bundle.prod (q22 (q30.run (q41.run i))) (q13 (q15.run (q21.run (q30.run (q41.run i)))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q5.run
            (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig - q31 (q41.run i) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run
            (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig) q85 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q84) :);
            have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q43 (pair y x) b (delta f)) _ q86 :); have q89 := (@Transfer.Prog.models_push q44 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) (scans q60) q88 (fringe y x f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Bundle.ctx
            (Bundle.prod (q22 (q30.run (q41.run i))) (q13 (q15.run (q21.run (q30.run (q41.run i))))))⟩, Bundle.ctx (Bundle.prod (q22 (q30.run (q41.run i))) (q22 (q30.run (q41.run i))))⟩) (fun i =>
            { Dest := Shape.Label (q16 (q21.run (q30.run (q41.run i)))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6
            (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig - q31 (q41.run i) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run
            (q15.run (q21.run (q30.run (q41.run i)))))).Sig)) }) q71 q87 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z b b) _ (@Transfer.Prog.models_push q44 _ _ q8 _ b.val _ _ q51 q46) :);
            have q92 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q65 q46 :); have q95 := (@Transfer.Prog.models_push q44
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q93 q94 (fst b b) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16
            (q21.run (q30.run (q41.run i)))) (q16 (q21.run (q30.run (q41.run i))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run
            (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run (q41.run i)))).Sig) q92 q91 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z b) _ q51 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q92 q46 :); have q99 := (@Transfer.Prog.models_push q44 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g)
            (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z b b) q98 g (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q16 (q21.run (q30.run
            (q41.run i))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩, q16 (q21.run (q30.run (q41.run i)))⟩) (fun i => LinearMap.id) q97 q96 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z b b) _
            (@Transfer.Prog.models_push q44 _ _ q8 _ b.val _ _ q51 q46) :); have q101 := (@Transfer.Prog.models_push q44 ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2)
            (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q93 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z b b) q98 g) (snd b b)
            (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q16 (q21.run (q30.run (q41.run i))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩, q16
            (q21.run (q30.run (q41.run i)))⟩, LinearMap.id⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run
            (q41.run i)))).Sig) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 z q62 b b g (snd b b)) _ q101 :); have q103 := (@Transfer.Prog.models_push q44
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q93 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
            (fun ρ => Shape.Hom ρ.1.2 ρ.2) q93 q94 (fst b b)) (Arr.comp g (snd b b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q16 (q21.run
            (q30.run (q41.run i))))⟩, q16 (q21.run (q30.run (q41.run i)))⟩, LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run
            (q41.run i)))).Sig⟩) (fun i => LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run
            (q41.run i)))).Sig) q95 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q16 (q21.run (q30.run (q41.run i)))) q68 q46 :); have q105 := (@Transfer.Prog.models_push q44
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) q93 (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) (batches q62) q67 q63) b.val) (delta g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Shape.prod (q16 (q21.run (q30.run (q41.run i)))) (q16 (q21.run
            (q30.run (q41.run i))))⟩, Bundle.prod (q22 (q30.run (q41.run i))) (q22 (q30.run (q41.run i)))⟩, q16 (q21.run (q30.run (q41.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run
            (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run (q41.run i)))).Sig - LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run
            (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run (q41.run i)))).Sig) q104 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q103) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z q62 q63 b (delta g)) _ q105 :);
            have q107 := (@Transfer.Prog.models_push q44 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Shot ρ.1.2.Ω) (fun ρ => Shot ρ.1.2.Ω) (scans
            (stage q63)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) (scans q60) q88 (fringe y x f))
            (fringe y y g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))⟩, Bundle.ctx (Bundle.prod (q22 (q30.run (q41.run i))) (q13 (q15.run (q21.run (q30.run (q41.run i))))))⟩, Bundle.ctx
            (Bundle.prod (q22 (q30.run (q41.run i))) (q22 (q30.run (q41.run i))))⟩, { Dest := Shape.Label (q16 (q21.run (q30.run (q41.run i)))), fn := DFunLike.coe (liftHom (LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run
            (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig - q31 (q41.run i) ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run
            (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q6 (q12.run (q15.run (q21.run (q30.run (q41.run i)))))).Sig)) }⟩) (fun i => { Dest := Shape.Label (q16 (q21.run (q30.run (q41.run i)))), fn := DFunLike.coe (liftHom
            (LinearMap.fst (Grid.𝕜 (q2 (q5.run (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run (q41.run i)))).Sig - LinearMap.id ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run
            (q12.run (q15.run (q21.run (q30.run (q41.run i))))))).g) (q16 (q21.run (q30.run (q41.run i)))).Sig (q16 (q21.run (q30.run (q41.run i)))).Sig)) }) q89 q106 :); have q108 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ∃ f, Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f ∧ ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.2.fn a = ρ.1.2.fn b ↔ ρ.2.fn (f a) = ρ.2.fn (f b)) _ _ q107 :); have q110 := (fun (q109 : ShelfModel.Sample) => q0 _ _ _ (q42 q109) :);
            have q111 := (Transfer.finish (Scan.Marginal (fringe y x f) (fringe y y g)) _ q108 q110 :); (Transfer.doneBase q44 _ q111 :) :); (Transfer.dischargeProof _ _ _ p _ q40 q112 :) :); (Transfer.discharge _ _
            (Input.Map z a b) _ _ q29 q113 :) :); (Transfer.discharge _ _ (batches b) _ _ q20 q115 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q3 q5) q12))) q116 :) :); (Transfer.discharge _ _ (batches a) _ _ q11 q118 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q121 :)
          exact Transfer.doneClose _ _ q123); clear x y f image p h k; intro capture capture x capture y f p)
      exact ⟨_,(Ctx.Project.of_reindex (y.prodView y).symm).comp
        (((Ctx.Project.refl _).prod p).comp (.of_reindex (y.prodView x))),fun _ _ => Iff.rfl⟩)
    rw [Scan.h,Scan.h,(fringe_sale ω k h f).fare,(fringe_sale ω k k _).fare] at e
    simpa [g] using e
  · have e := Scan.marginal ω (x.scan f) (y.scan (HX.Knobs.id _)) h (by
      (suffices q0 : ∀ (capture : Frame)
         (capture_1 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} (capture_2 : Shape capture.g) {y : Bundle (Catalog.tokens capture.C) capture_2} {f : Shape.Hom capture_1 capture_2}, Ctx.Project (α := Catalog.Sym
         (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx y) (DFunLike.coe (β := fun (x : Shape.Label capture_1) => Shape.Label capture_2) (liftHom f)) → ∃ (f_1 : (Bundle.ctx x).Ω (α := Catalog.Sym
         (Catalog.tokens capture.C)) → (Bundle.ctx y).Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens capture.C)) (Bundle.ctx x) (Bundle.ctx y) f_1 ∧ ∀ (a b : (Bundle.ctx x).Ω
         (α := Catalog.Sym (Catalog.tokens capture.C))), Eq (α := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
         (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label capture_1) => Shape.Label capture_2) (liftHom f) })
         (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label capture_1) => Shape.Label capture_2) (liftHom f) } a)
         (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (β := fun (x : Shape.Label capture_1) => Shape.Label capture_2) (liftHom f) } b) ↔ Eq (α := Shot.Dest (X := (Bundle.ctx y).Ω (α := Catalog.Sym
         (Catalog.tokens capture.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) })
         (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) } (f_1 a))
         (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) } (f_1 b)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := Input.shapes z
          have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q71 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
            have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q9 :); have q70 := (fun (q11 : Reidx q4.stage)
            (q12 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run i))).C) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q68 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q2 (q4.run
            (q11.run (q14.run i)))).g) (q16 : Rep q14.stage b.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q18 :); have q67 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run (q14.run (q20.run i))))).C) (q15 (q20.run i)))
            (q22 : Rep q20.stage y q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run
            (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run i)) q26
            (@Rep.reidx _ q7 _ b.val q15 q16 q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q27 :); have q65 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q11.run
            (q14.run (q20.run (q29.run i))))) (q15 (q20.run (q29.run i)))) (q31 : Rep q29.stage f q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run
            (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ q23 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run
            (q29.run i))))) q32 (Rep.reidx q25 q29) :); have q34 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q14) q20) q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
            (batches a) _ x _ (fun i => q12 (q14.run (q20.run (q29.run i)))) q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run (q29.run i))) q35 (@Rep.reidx _ q7 _ b.val _
            (@Rep.reidx _ q7 _ b.val q15 q16 q20) q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.2) (batches b) _ y _ (fun i => q21 (q29.run i)) q36 (@Rep.reidx _ _ _ y q21 q22 q29) :);
            have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ q30 q37 q31 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => Ctx.Project (Bundle.ctx ρ.1.1.1.2) (Bundle.ctx ρ.1.2)
            (DFunLike.coe (liftHom ρ.2))) _ _ q38 :); have q64 := (fun (q40 : Reidx q29.stage) (q41 : ∀ (i : ShelfModel.Sample), Ctx.Project (Bundle.ctx (q12 (q14.run (q20.run (q29.run (q40.run i)))))) (Bundle.ctx (q21 (q29.run
            (q40.run i)))) (DFunLike.coe (liftHom (q30 (q40.run i))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run (q29.run (q40.run i)))))))
            (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q23 q29) q40) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run
            (q29.run (q40.run i)))))) q42 (Rep.reidx (Rep.reidx q25 q29) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q12 (q14.run (q20.run (q29.run
            (q40.run i))))) q43 (@Rep.reidx _ _ _ x _ q34 q40) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q44 :); have q46 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run
            (q40.run i))))))⟩) (fun i => Bundle.ctx (q12 (q14.run (q20.run (q29.run (q40.run i)))))) q42 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q15 (q20.run (q29.run (q40.run i)))) q42
            (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q15 q16 q20) q29) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) _ y _ (fun i => q21
            (q29.run (q40.run i))) q47 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q21 q22 q29) q40) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z b y) _ q48 :); have q50 := (@Transfer.Prog.models_push q40.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (stage y) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run
            (q40.run i))))))⟩, Bundle.ctx (q12 (q14.run (q20.run (q29.run (q40.run i)))))⟩) (fun i => Bundle.ctx (q21 (q29.run (q40.run i)))) q46 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _
            (fun i => q15 (q20.run (q29.run (q40.run i)))) q44 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q15 q16 q20) q29) q40) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a b) _ f _ (fun i => q30 (q40.run i)) q51 (@Rep.reidx _ _ _ f q30 q31 q40) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z a x b f) _ q52 :);
            have q54 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) (scans (stage x))
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (stage y)) (scan x f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run
            (q20.run (q29.run (q40.run i))))))⟩, Bundle.ctx (q12 (q14.run (q20.run (q29.run (q40.run i)))))⟩, Bundle.ctx (q21 (q29.run (q40.run i)))⟩) (fun i =>
            { Dest := Shape.Label (q15 (q20.run (q29.run (q40.run i)))), fn := DFunLike.coe (liftHom (q30 (q40.run i))) }) q50 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run
            (q29.run (q40.run i)))) q48 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q15 q16 q20) q29) q40) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z b) _ q47 :);
            have q57 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z b b)
            (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
            (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) y) b.val)
            (HX.Knobs.id b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run (q40.run i))))))⟩, q15 (q20.run (q29.run (q40.run i)))⟩, q21 (q29.run (q40.run i))⟩, q15 (q20.run (q29.run (q40.run i)))⟩) (fun i =>
            LinearMap.id) q55 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z b y b (HX.Knobs.id b)) _ q57 :); have q59 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Shot ρ.1.2.Ω) (fun ρ => Shot ρ.1.2.Ω) (scans (stage y)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Shot ρ.1.2.Ω) (scans (stage x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) (stage x)) (stage y)) (scan x f)) (scan y (HX.Knobs.id b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run (q40.run i))))))⟩, Bundle.ctx (q12 (q14.run (q20.run
            (q29.run (q40.run i)))))⟩, Bundle.ctx (q21 (q29.run (q40.run i)))⟩, { Dest := Shape.Label (q15 (q20.run (q29.run (q40.run i)))), fn := DFunLike.coe (liftHom (q30 (q40.run i))) }⟩) (fun i =>
            { Dest := Shape.Label (q15 (q20.run (q29.run (q40.run i)))), fn := DFunLike.coe (liftHom LinearMap.id) }) q54 q58 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ∃ f, Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f ∧ ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.2.fn a = ρ.1.2.fn b ↔ ρ.2.fn (f a) = ρ.2.fn (f b)) _ _ q59 :); have q62 := (fun (q61 : ShelfModel.Sample) => q0 _ _ _ (q41 q61) :); have q63 := (Transfer.finish
            (Scan.Marginal (scan x f) (scan y (HX.Knobs.id b))) _ q60 q62 :); (Transfer.doneBase q40.stage _ q63 :) :); (Transfer.dischargeProof _ _ _ p _ q39 q64 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q28 q65 :) :);
            (Transfer.discharge _ _ (batches b) _ _ q19 q67 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q68 :) :); (Transfer.discharge _ _ (batches a) _ _ q10 q70 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
            (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q73 :)
          exact Transfer.doneClose _ _ q75); clear x y f image p h k; intro capture capture x capture y f p); exact ⟨_,p,fun _ _ => Iff.rfl⟩)
    rw [x.scan_eq ω h,y.scan_eq ω k,HX.Zone.image_id] at e
    exact e.ge
