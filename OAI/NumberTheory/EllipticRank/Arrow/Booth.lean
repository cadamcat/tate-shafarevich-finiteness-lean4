-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Arrow.Repeat
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Factor
public import OAI.NumberTheory.EllipticRank.Arrow.Hall
public import OAI.NumberTheory.RankCircuits.HX.DescPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- Unpadding the hall (pad projection): whole, of width dimension.
See `solos_bijective`: hall is exactly product of booth over pad. -/
@[implicit_reducible] def booth : m.C.Obj :=
  ((z.hall m).num.image (z.pick 0)).obj

instance : (z.booth m).Whole where
  den := rfl
  le U := by
    change U ≤ (z.hall m).num.image (z.pick 0)
    intro s x hx
    refine Zone.mem_image.mpr ⟨_, Whole.le (z.hall m) _ (Zone.act_mem_image (z.poke 0) hx), ?_⟩
    rw [← act_comp,pick_poke,act_id]

theorem ht_booth : m.ht (z.booth m).num = 0 :=
  le_antisymm ((m.ht_isWeight.image_le ..).trans_eq (z.ht_hall m)) (m.ht_isWeight.nonneg _)

set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.pi FQ.Input.reg FQ.Input.tuple padWire rawWire

theorem inverse_exists :
    ∃ g, (Knobs.tuple z.pick).comp g = Knobs.id _ ∧
      g.comp (Knobs.tuple z.pick) = Knobs.id _ := by
  (suffices q0 : ∀ (P : Production), ∀ (capture : Shape (Production.frame P).g), (@Exists (Finite (Scenery.Pad P.toScenery)) (fun (x5 : Finite (Scenery.Pad P.toScenery)) => @Eq (Shape (Production.frame P).g) capture (Shape.pi fun
     (i : Scenery.Pad P.toScenery) => Scenery.Raw P.toScenery (Production.shard P)))) → @Exists (Shape.Hom capture (Scenery.Stereo P.toScenery (Production.shard P))) (fun (g : Shape.Hom capture (Scenery.Stereo P.toScenery
     (Production.shard P))) => @And (@Eq (Shape.Hom capture capture) (@LinearMap.comp (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) capture.Sig ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) capture.Sig _ _ _ _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) _ capture.mod ((Scenery.Stereo P.toScenery (Production.shard P)).mod) capture.mod (RingHom.id (Grid.𝕜
     (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (@FQ.Input.knobs._proof_2 (@Sigma.mk
     ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (@Sigma.mk
     ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, capture⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, capture⟩)
     (@FQ.Input.want (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) capture) _ (@LinearMap (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) _ _ (@RingHom.id (Grid.𝕜
     (Production.frame P).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (Production.frame P).g) _)) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((i : Scenery.Pad P.toScenery) → ((fun i => Scenery.Raw P.toScenery
     (Production.shard P)) i).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Pi.addCommMonoid (Scenery.Pad P.toScenery) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i =>
     ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid)) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (@Pi.module (Scenery.Pad P.toScenery) (fun i => ((fun i => Scenery.Raw P.toScenery
     (Production.shard P)) i).Sig) (Grid.𝕜 (Production.frame P).g) Pi.semiring (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid) (fun i => ((fun i => Scenery.Raw P.toScenery
     (Production.shard P)) i).mod))) (@LinearMap.pi (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) (Scenery.Pad P.toScenery) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid)
     ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid) (fun i =>
     ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod) (fun (i : Scenery.Pad P.toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) ((fun i =>
     Scenery.Raw P.toScenery (Production.shard P)) i)) _ (@GermKit.D.type ((fun (i : Scenery.Pad P.toScenery) =>
     { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery (Production.shard P) i }) i)) (@GermKit.D.val ((fun
     (i : Scenery.Pad P.toScenery) => { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery
                                          (Production.shard P) i }) i)))))) g)) (@FQ.Input.want (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) capture) _ (@LinearMap (Grid.𝕜 (Production.frame P).g)
     (Grid.𝕜 (Production.frame P).g) _ _ (@RingHom.id (Grid.𝕜 (Production.frame P).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (Production.frame P).g) _)) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig)
     ((i : Scenery.Pad P.toScenery) → ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Pi.addCommMonoid (Scenery.Pad P.toScenery) (fun i => ((fun i =>
     Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid)) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (@Pi.module
     (Scenery.Pad P.toScenery) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (Grid.𝕜 (Production.frame P).g) Pi.semiring (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid)
     (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod))) (@LinearMap.pi (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) (Scenery.Pad P.toScenery) _
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i => ((fun i =>
     Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod) (fun (i : Scenery.Pad P.toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame P).g)
     (Scenery.Stereo P.toScenery (Production.shard P)) ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i)) _ (@GermKit.D.type ((fun (i : Scenery.Pad P.toScenery) =>
     { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery (Production.shard P) i }) i)) (@GermKit.D.val ((fun
     (i : Scenery.Pad P.toScenery) => { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery
                                          (Production.shard P) i }) i))))) g) LinearMap.id) (@Eq (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))
     (@LinearMap.comp (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) capture.Sig ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) _ _ _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod) capture.mod ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g))
     (@FQ.Input.knobs._proof_2 (@Sigma.mk ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
     (⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, capture⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, g⟩) (@FQ.Input.want (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery
     (Production.shard P)) capture) _ (@LinearMap (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) _ _ (@RingHom.id (Grid.𝕜 (Production.frame P).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (Production.frame P).g) _))
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((i : Scenery.Pad P.toScenery) → ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid)
     (@Pi.addCommMonoid (Scenery.Pad P.toScenery) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid))
     ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (@Pi.module (Scenery.Pad P.toScenery) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (Grid.𝕜 (Production.frame P).g) Pi.semiring (fun i => ((fun i =>
     Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod))) (@LinearMap.pi (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) (Scenery.Pad P.toScenery) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (fun i => ((fun i => Scenery.Raw P.toScenery
     (Production.shard P)) i).Sig) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod) (fun (i : Scenery.Pad P.toScenery) =>
     @FQ.Input.want (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i)) _ (@GermKit.D.type ((fun (i : Scenery.Pad P.toScenery) =>
     { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery (Production.shard P) i }) i)) (@GermKit.D.val ((fun
     (i : Scenery.Pad P.toScenery) => { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery
                                          (Production.shard P) i }) i))))))) g (@FQ.Input.want (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) capture) _ (@LinearMap (Grid.𝕜 (Production.frame P).g)
     (Grid.𝕜 (Production.frame P).g) _ _ (@RingHom.id (Grid.𝕜 (Production.frame P).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (Production.frame P).g) _)) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig)
     ((i : Scenery.Pad P.toScenery) → ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Pi.addCommMonoid (Scenery.Pad P.toScenery) (fun i => ((fun i =>
     Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid)) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (@Pi.module
     (Scenery.Pad P.toScenery) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (Grid.𝕜 (Production.frame P).g) Pi.semiring (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid)
     (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod))) (@LinearMap.pi (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) (Scenery.Pad P.toScenery) _
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).Sig) (fun i => ((fun i =>
     Scenery.Raw P.toScenery (Production.shard P)) i).add.toAddCommMonoid) (fun i => ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i).mod) (fun (i : Scenery.Pad P.toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame P).g)
     (Scenery.Stereo P.toScenery (Production.shard P)) ((fun i => Scenery.Raw P.toScenery (Production.shard P)) i)) _ (@GermKit.D.type ((fun (i : Scenery.Pad P.toScenery) =>
     { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery (Production.shard P) i }) i)) (@GermKit.D.val ((fun
     (i : Scenery.Pad P.toScenery) => { type := @Shape.Hom (Production.frame P).g (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Raw P.toScenery (Production.shard P)), val := Scenery.pick P.toScenery
                                          (Production.shard P) i }) i)))))) LinearMap.id)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q8 := fixed FQ.Frame
      let q9 := input z
      let q15 := FQ.Input.shapes q9
      let q16 := Pad z
      have q22 := @instAllLegalSubtype _ _ _ (NSA.instAllLegalEl q15) (fun a => FQ.Input.Active q9 a)
      have q25 := fun (q17 : Probe) => have q23 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q17.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El q16) (q21 : Plot q20) => @legal_auto _ _ _ q22 (rawWire z) q18 :);
        (@plot_fun q17 (fun i => NSA.Obj.El q16) (fun i x => FQ.Input.Reg q9) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q16) (fun i x => instLawSubtype fun a => FQ.Input.Active q9 a) (fun i x =>
           rawWire z) q23 :)
      have q26 := @FQ.Input.packs q9 q16 (@instSmallGPad _ qi1) (fun x => rawWire z) q25
      let q45 : (FQ.Input.Reg q9) := @Knobs.pi (@Sig.toKnobs q9.G (FQ.Input.sig q9)) q16 fun (i : NSA.Obj.El q16) => @rawWire z qi1
      let q49 := padWire z
      let q56 := FQ.Input.Map q9 q45 q49
      let q57 := Knobs.tuple (pick z)
      have q62 := @FQ.Input.tuple._proof_1 q9 q16 q49 (fun x => rawWire z) (pick z)
      let q78 := FQ.Input.Map q9 q49 (rawWire z)
      let q98 := FQ.Input.Map q9 q49 q45
      have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q119 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 z.p) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q8 _ q9.f _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q118 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run i)))).g) (q14 : Rep q12.stage
        (FQ.Input.many q9 fun (x : NSA.Obj.El q16) => rawWire z).val q13) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Scenery.Pad (q2 (q4.run (q12.run i))).toScenery)
        (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q12))) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q8 _ q9.f _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) q27 (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q12))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ ((FQ.Input.many q9 fun
        (x : NSA.Obj.El q16) => rawWire z).val) _ q13 q28 q14 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q8 _ q9.f _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q12))) :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q30 :); have q38 := (fun (q32 : NSA.Obj.El q16) (q33 : Reidx q12.stage) (q34 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run (q12.run (q33.run i)))).toScenery)
        (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q12) q33) :); (Transfer.Prog.rep_read _ _ _ _ _ (rawWire._proof_1 z) _ q36 :) :); have q39 := (opack_rep q16 q15 (fun i => (rawWire z).val) _ (fun i => Shape (Production.frame (q2 (q4.run (q12.run i)))).g)
        (fun i i_1 => Scenery.Raw (q2 (q4.run (q12.run i))).toScenery (Production.shard (q2 (q4.run (q12.run i))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q12))) q31 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Shape ρ.1.2.g) (Arr q16 q15) _ (opack fun i => (rawWire z).val) _
        (fun i i_1 => Scenery.Raw (q2 (q4.run (q12.run i))).toScenery (Production.shard (q2 (q4.run (q12.run i))))) q29 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) _ _ q40 :);
        have q117 := (fun (q42 : Reidx q12.stage) (q43 : ∀ (i : ShelfModel.Sample), ∃ (x : Finite (Scenery.Pad (q2 (q4.run (q12.run (q42.run i)))).toScenery)), Eq (α := Shape (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (q13
        (q42.run i)) (Shape.pi fun (i_1 : Scenery.Pad (q2 (q4.run (q12.run (q42.run i)))).toScenery) => Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q8 _ q9.f _ (fun i => Production.frame (q2 (q4.run (q12.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8
        (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q12) q42))) :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q15 _ q45.val _ (fun i => q13 (q42.run i)) q44 (@Rep.reidx _ q15 _ _ q13 q14 q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run
        (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q47 :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q15 _ q49.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) q46 q48 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q50 :); have q112 := (fun (q52 : (FQ.Input.sig q9).Arr q45 q49) (q53 : Reidx q42.stage) (q54 : (i : ShelfModel.Sample) → Shape.Hom (q13 (q42.run (q53.run i))) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))))) (q55 : Rep q53.stage q52 q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q8 _ q9.f _ (fun i => Production.frame (q2
        (q4.run (q12.run (q42.run (q53.run i)))))) (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ q45.val _ (fun i => q13 (q42.run
        (q53.run i))) q58 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q42) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ q49.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) q59 (@Transfer.Prog.rep_read _ _ _ _ _ q15 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53))) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q15 _ q45.val _ (fun i => q13 (q42.run
        (q53.run i))) q60 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q42) q53) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ q49.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) q58 (@Transfer.Prog.rep_read _ _ _ _ _ q15 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53))) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ ((FQ.Input.many q9 fun
        (x : NSA.Obj.El q16) => rawWire z).val) _ (fun i => q13 (q42.run (q53.run i))) q63 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q42) q53) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q16 _ (fun i => Scenery.Pad (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery) q64 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53))) :); have q71 := (fun (q66 : NSA.Obj.El q16) (q67 : Reidx q53.stage)
        (q68 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run (q12.run (q42.run (q53.run (q67.run i)))))).toScenery) (q69 : Rep q67.stage q66 q68) => Transfer.Prog.rep_read _ _ _ _ _ (rawWire._proof_1 z) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53) q67)) :); have q72 := (opack_rep q16 q15 (fun i => (rawWire z).val) _
        (fun i => Shape (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (fun i i_1 => Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))))
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53)))
        (@Transfer.Prog.rep_readType _ _ _ _ _ q58) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Arr q16 q15) _ (opack fun i => (rawWire z).val) _ (fun i i_1 => Scenery.Raw (q2 (q4.run (q12.run
        (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) q65 q72 :); have q92 := (fun (q74 : NSA.Obj.El q16) (q75 : Reidx q53.stage) (q76 : (i : ShelfModel.Sample) → Scenery.Pad (q2
        (q4.run (q12.run (q42.run (q53.run (q75.run i)))))).toScenery) (q77 : Rep q75.stage q74 q76) => have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53) q75)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) q8 _ q9.f _
        (fun i => Production.frame (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i))))))) (@Transfer.Prog.models_empty q75.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53) q75)) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q15 _ q49.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))))) q80 q81 :);
        have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (rawWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53) q75)) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ ((rawWire z).val) _ (fun i => Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run
        (q75.run i)))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))))) q82 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q84 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q78 _ (fun (i : ShelfModel.Sample) => Shape.Hom (g := (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i))))))).g) (Scenery.Stereo
        (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))).toScenery
        (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i))))))))) (@Transfer.Prog.models_empty q75.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
        (q4.run (q12.run (q42.run (q53.run (q75.run i)))))) (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53) q75) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) q16 _ q74 _ q76 q87 q77 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@pick._proof_1 _ qi1 q74) _ q88 :);
        have q90 := (@Transfer.Prog.models_push q75.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q78 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q78) (pick z q74) (fun
        (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Shape.Hom (g := (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i))))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run
        (q75.run i)))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run
        (q53.run (q75.run i)))))))))) (fun i => Scenery.pick (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i)))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run (q75.run i))))))) (q76 i)) q86 q89 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q78 (pick z q74)) _ q90 :) :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q42) q53 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q42.run (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) q93 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q94 :);
        have q96 := (@opack_rep q53.stage q16 Dyn (fun i => ibox (pick z i)) (fun i => Scenery.Pad (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery) (fun i => GermKit.D) (fun (i : ShelfModel.Sample) (i_1 : Scenery.Pad (q2 (q4.run
        (q12.run (q42.run (q53.run i))))).toScenery) => { type := Shape.Hom (g := (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard
                                                            (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run
                                                            (q53.run i))))))), val := Scenery.pick (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))) i_1 }) q95
        (@Transfer.tr_std q53.stage (Type 1) GermKit.D) q92 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → GermKit.D) (Arr q16 Dyn) _ (opack fun i => ibox (pick z i)) _ (fun (i : ShelfModel.Sample) (i_1 : Scenery.Pad (q2
        (q4.run (q12.run (q42.run (q53.run i))))).toScenery) => { type := Shape.Hom (g := (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery
                                                                    (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run
                                                                    (q12.run (q42.run (q53.run i))))))), val := Scenery.pick (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run
                                                                    (q53.run i)))))) i_1 }) q73 q96 :); have q99 := (@Transfer.Prog.models_push q53.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q98 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q15
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q8 Transfer.Prog.empty q9.f) q45.val) q49.val) q45.val) q57 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))⟩, q13 (q42.run
        (q53.run i))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))⟩, q13 (q42.run (q53.run i))⟩) (fun (i : ShelfModel.Sample) => @FQ.Input.want
        (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (q13 (q42.run
        (q53.run i)))) _ ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run
        (q53.run i)))))).g] Scenery.Pad (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery → (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))).Sig)
        (@LinearMap.pi (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run
        (q53.run i))))))).Sig) (Scenery.Pad (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery) _ _ _ (fun i_1 => (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run
        (q53.run i))))))).Sig) _ _ (fun (x68 : Scenery.Pad (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2
        (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run
        (q42.run (q53.run i)))))))) _ (@GermKit.D.type (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard
        (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))) x68))) (@GermKit.D.val (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2
        (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run
        (q42.run (q53.run i)))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))) x68)))))) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q97) :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q56 _ q52 _ q54 q99 q55 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@FQ.Input.knobs._proof_3 q9 q45 q49 q45 q57 q52) _ q100 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 q9 q45) _ q59 :); have q103 := (Transfer.tr_eq _ _ (Knobs.Arr.comp q57 q52) (@Knobs.id ((FQ.Input.sig q9).toKnobs) q45) _ _ q101 q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ q45.val _ (fun i => q13 (q42.run (q53.run i))) q63 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q42) q53) :);
        have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q94 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q15 _ q49.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) q104 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q56 _ q52 _ q54 q106 q55 :);
        have q108 := (@Transfer.Prog.models_push q53.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q98
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q56 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q15 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) q8 Transfer.Prog.empty q9.f) q49.val) q45.val) q49.val) q52) q57 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run
        (q12.run (q42.run (q53.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))⟩, q13 (q42.run (q53.run i))⟩, Scenery.Stereo (q2 (q4.run
        (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))⟩, q54 i⟩) (fun (i : ShelfModel.Sample) => @FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run
        (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (q13 (q42.run (q53.run i)))) _ ((Scenery.Stereo (q2 (q4.run (q12.run
        (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g] Scenery.Pad (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery → (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))).Sig) (@LinearMap.pi (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run
        (q42.run (q53.run i)))))).g) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))).Sig) (Scenery.Pad (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery) _ _ _ (fun i_1 => (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))).Sig) _ _ (fun (x68 : Scenery.Pad (q2 (q4.run
        (q12.run (q42.run (q53.run i))))).toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery
        (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))))) _ (@GermKit.D.type
        (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run
        (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery
        (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))) x68))) (@GermKit.D.val (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run (q53.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run
        (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i))))))))
        (Scenery.pick (q2 (q4.run (q12.run (q42.run (q53.run i))))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run (q53.run i)))))) x68)))))) q107 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q97) :);
        have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@FQ.Input.knobs._proof_3 q9 q49 q45 q49 q52 q57) _ q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 q9 q49) _ q63 :); have q111 := (Transfer.tr_eq _ _
        (Knobs.Arr.comp q52 q57) (@Knobs.id ((FQ.Input.sig q9).toKnobs) q49) _ _ q109 q110 :); (Transfer.tr_and _ _ _ _ q103 q111 :) :); have q113 := (@Transfer.tr_ex q42.stage q56 (fun i => Shape.Hom (q13 (q42.run i)) (Scenery.Stereo (q2
        (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) (fun (g : (FQ.Input.sig q9).Arr q45 q49) => @And (@Eq ((FQ.Input.sig q9).Arr q45 q45) (Knobs.Arr.comp q57 g) (@Knobs.id
        ((FQ.Input.sig q9).toKnobs) q45)) (@Eq ((FQ.Input.sig q9).Arr q49 q49) (Knobs.Arr.comp g q57) (@Knobs.id ((FQ.Input.sig q9).toKnobs) q49))) (fun (i : ShelfModel.Sample) => fun (g : Shape.Hom (q13 (q42.run i)) (Scenery.Stereo (q2
        (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) => @And (@Eq (Shape.Hom (q13 (q42.run i)) (q13 (q42.run i))) (@LinearMap.comp (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run
        (q42.run i))))).g) (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) ((q13 (q42.run i)).Sig) ((Scenery.Stereo (q2 (q4.run (q12.run
        (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) ((q13 (q42.run i)).Sig) _ _ _ _ _ _ ((q13 (q42.run i)).mod) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2
        (q4.run (q12.run (q42.run i)))))).mod) ((q13 (q42.run i)).mod) (RingHom.id (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)) (RingHom.id (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)) (RingHom.id
        (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)) _ (@FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery
        (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (q13 (q42.run i))) _ ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2
        (q4.run (q12.run (q42.run i))))).g] Scenery.Pad (q2 (q4.run (q12.run (q42.run i)))).toScenery → (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) (@LinearMap.pi
        (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) (Scenery.Pad (q2 (q4.run (q12.run
        (q42.run i)))).toScenery) _ _ _ (fun i_1 => (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) _ _ (fun (x50 : Scenery.Pad (q2 (q4.run (q12.run
        (q42.run i)))).toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))
        (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) _ (@GermKit.D.type (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)
        (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run
        (q42.run i))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))) x50))) (@GermKit.D.val (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run
        (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run
        (q12.run (q42.run i))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))) x50)))))) g) LinearMap.id) (@Eq (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run
        (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run
        (q12.run (q42.run i))))))) (@LinearMap.comp (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run
        (q42.run i))))).g) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) ((q13 (q42.run i)).Sig) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery
        (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) _ _ _ _ _ _ ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).mod) ((q13 (q42.run i)).mod)
        ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).mod) (RingHom.id (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)) (RingHom.id (Grid.𝕜
        (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)) (RingHom.id (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)) _ g (@FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g)
        (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (q13 (q42.run i))) _ ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run
        (q12.run (q42.run i)))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g] Scenery.Pad (q2 (q4.run (q12.run (q42.run i)))).toScenery → (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery
        (Production.shard (q2 (q4.run (q12.run (q42.run i)))))).Sig) (@LinearMap.pi (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) ((Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2
        (q4.run (q12.run (q42.run i)))))).Sig) (Scenery.Pad (q2 (q4.run (q12.run (q42.run i)))).toScenery) _ _ _ (fun i_1 => (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run
        (q42.run i)))))).Sig) _ _ (fun (x50 : Scenery.Pad (q2 (q4.run (q12.run (q42.run i)))).toScenery) => @FQ.Input.want (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run
        (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (Scenery.Raw (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) _ (@GermKit.D.type (@GermKit.D.mk
        (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (Scenery.Raw (q2 (q4.run (q12.run
        (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))) x50))) (@GermKit.D.val
        (@GermKit.D.mk (@Shape.Hom ((Production.frame (q2 (q4.run (q12.run (q42.run i))))).g) (Scenery.Stereo (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i)))))) (Scenery.Raw (q2 (q4.run
        (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q42.run i))))))) (Scenery.pick (q2 (q4.run (q12.run (q42.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run
        (q42.run i))))) x50))))))) LinearMap.id)) q51 q112 :); have q115 := (fun (q114 : ShelfModel.Sample) => q0 _ _ (q43 q114) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q113 q115) :) :);
        (Transfer.dischargeProof _ _ _ q26 _ q41 q117 :) :); (Transfer.discharge _ _ q15 _ _ q11 q118 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q121 :)
      exact Transfer.doneClose _ _ q123); intro P capture hp)

  obtain ⟨_,rfl⟩ := hp
  refine ⟨(P.pack P.shard).symm.toLinearMap,?_⟩
  simp only [FQ.Input.want_self]
  exact ⟨rfl,rfl⟩

abbrev solo (j : z.Pad) : z.hall m ⟶ₕ z.booth m := (z.hall m).byMap _ (z.pick j)
abbrev returnTo (j : z.Pad) : z.booth m ⟶ₕ z.hall m := (z.booth m).byMap _ (z.poke j)

@[simp] theorem solo_return (j) {s} (x : (z.booth m).El s) :
    z.solo m j (z.returnTo m j x) = x := by
  unfold solo returnTo; rw [← Hom.comp_apply, ← byMap_comp,pick_poke]
  exact Hom.id_apply x

theorem legal_solo : Legal (z.solo m) := by unfold solo; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_byMap J) (legal_auto (hall z m) J)) (legal_auto (booth z m) J)) (plot_proof fun i =>
                                              instWholeHall z m)) (plot_proof fun i => instWholeBooth z m)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom
  (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Production)
  (fun ρ => Scenery.Pad ρ.2.toScenery) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›))
theorem legal_returnTo : Legal (z.returnTo m) := by unfold returnTo; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_byMap J) (legal_auto (booth z m) J)) (legal_auto (hall z m) J)) (plot_proof
                                                      fun i => instWholeBooth z m)) (plot_proof fun i => instWholeHall z m)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom
  (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.poke ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Production)
  (fun ρ => Scenery.Pad ρ.2.toScenery) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›))

theorem solos_bijective : (Hom.pi (z.solo m)).Bijective := by
  obtain ⟨g,hg,gh⟩ := z.inverse_exists
  have e : (z.hall m).byMap (Πₕ _ : z.Pad, z.booth m) (Knobs.tuple z.pick) =
      Hom.pi (z.solo m) :=
    Descends.hom_tuple (hA := by exact fun I => plot_fun fun J r x a => legal_auto (booth z m) J)
      (hf := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Production) × Scenery.Pad ρ.2.toScenery) (fun ρ => Shape.Hom (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))
                  (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))) (fun ρ => Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery)
      (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›)) fun i => (z.hall m).descends (z.booth m) (z.pick i)
  rw [← e]
  refine Hom.bijective_of_inverse ((Πₕ _ : z.Pad, z.booth m).byMap (z.hall m) g) ?_ ?_
  · intro x; rw [← Hom.comp_apply, ← byMap_comp, gh]; exact Hom.id_apply x
  · intro x; rw [← Hom.comp_apply, ← byMap_comp, hg]; exact Hom.id_apply x

theorem dims_booth : z.G.res z.pad * (z.booth m).dim = (z.hall m).dim := by
  rw [(z.solos_bijective m).dim_eq, HX.Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (booth z m) J) (fun _ : z.Pad => z.booth m), Scale.sum_const, card_pad]

theorem pad_pos_res : 0 < z.G.res z.pad := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               let q2 : (Hy ℝ) := hnatCast (pad z)
                                               let q3 := Scale.res z.G q2
                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                               let q7 := Tropic.Step.one q6
                                               have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                               let q12 := Tropic.Step.two q6
                                               let q13 := q2 - Scale.R.val q3
                                               let q14 := width z
                                               let q15 := q2 * q14
                                               let q16 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h =>
                                                                                  q14) fun h => q15))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => volume z) fun h => Tropic.Op.sub q6 q7 q2) (Tropic.fork q6 7 (fun h =>
                                                 Tropic.Op.sub q6 q7 q14) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (volume z) q15) fun h => Scale.R.val q3))) }
                                               have q17 := Tropic.spot_intro q6 q16 6 (Tropic.Op.sub q6 q7 q2) 13 rfl rfl
                                               have q18 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 q2)) (Tropic.Op.leSub q6 q7 q2) (@And.left _ _ (@dimensions z qi1))
                                               have q23 := fun (q11 : ¬Tropic.Cmp q6 q12 q7 q2) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q16 2 q2 13 rfl rfl) q11 :); have q20 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q18) :);
                                                 have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 2 q2 13 rfl rfl) q7 _
                                                 (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) (@Tropic.Op.subRow q6 q7 q2))) _ q20 :);
                                                 (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q21 0 (@Tropic.checked q6 q16 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                               have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q10
                                               have q27 := @Iff.mp (1 ≤ q14) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 q14)) (Tropic.Op.leSub q6 q7 q14) (@And.left _ _ (@And.right _ _ (@dimensions z qi1)))
                                               have q28 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q16 7 _ 13 rfl rfl) q27
                                               have q32 := fun (q25 : ¬Tropic.Promo q6 true q7 q14) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q7 _
                                                 (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 7 _ 13 rfl rfl) q14 _ (@Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl)
                                                 (@Tropic.Op.subRow q6 q7 q14))) _ q29 :); (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 13 7))))) q30 0 (@Tropic.checked q6 q16 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                               have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                                               have q34 := Tropic.Step.prod_nz q6 q2 q14 q15 rfl q24 (Tropic.Step.cmp_link _ q12 _ _ q33 q10)
                                               have q35 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q16 2 q2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q15 13 rfl rfl) (@Eq.refl
                                                 (Hy ℝ) q15) q34
                                               have q36 := Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q35)
                                               have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl))) _ q36
                                               have q38 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                               have q40 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 8 _ 13 rfl rfl) q15 _
                                                 (Tropic.spot_intro q6 q16 4 q15 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 (volume z) 13 rfl rfl) (@Tropic.Op.subRow q6 _ q15)))
                                               have q42 := And.left (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                               have q43 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (volume z) q15)) (Tropic.Op.eqSub q6 (volume z) q15) q42
                                               have q44 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q16 8 _ 13 rfl rfl) (Tropic.Step.of_zero _ _ false q43)
                                               have q49 := fun (q47 : ¬Tropic.Good q6 true false q14) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.sign_cover _ _ q47)
                                               have q50 := Tropic.Step.prod_sign q6 q2 q14 q15 rfl false false (trop_hnatCast (pad z)) (Classical.byContradiction q49)
                                               have q52 := fun (q46 : Tropic.Good q6 true true q15) => Tropic.Step.prod_nz q6 q2 q14 q15 rfl q24 (Tropic.Step.cmp_link _ q12 _ _ q33 q10) (Tropic.Step.sign_zero _ _ q50 q46)
                                               have q54 := fun (q39 : ¬Tropic.Promo q6 true q15 (volume z)) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 5 (volume z) 13 rfl rfl) q39 :);
                                                 have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q41 (Tropic.Pack.spot (Nat.pow 13 8)) q44 :);
                                                 (Tropic.Lin.finish q6 q16 true q15 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q6 q16 4 q15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked q6 q16 _ 13 rfl rfl) q52 :)
                                               have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                                               have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 5 (volume z) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) q38 (Tropic.Step.cmp_link _ q12 _ _ q55 q34)
                                                 (Tropic.Mag.rootMark q6 (Scale.v z.G))
                                               have q57 := Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q12 q7 _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) q14 _
                                                 (Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) q33 q10 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q12 q15 _ (Tropic.spot_intro q6 q16 4 q15 13 rfl rfl) _ _
                                                 (Tropic.spot_intro q6 q16 5 (volume z) 13 rfl rfl) q55 q34 (@Tropic.Mag.twoMark q6 _)))
                                               have q59 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v z.G) q2 q7) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) _ _
                                                 (@Tropic.spot_intro q6 _ 2 q2 13 rfl rfl) q4 q10 _ (Tropic.Mag.plus _ _ _ _ q37 _ q57) (@Tropic.checked q6 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                                               have q60 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q2) (Classical.byContradiction q59)
                                               have q61 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q13) (@Iff.refl _) q60
                                               have q63 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 q13 _ (@Tropic.spot_intro q6 q16 0 q13 13 rfl rfl) _ _
                                                 (@Tropic.spot_intro q6 q16 9 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q16 2 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q16 _ _ q17 q2 _
                                                 (Tropic.spot_intro q6 q16 2 q2 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) (@Tropic.Op.subRow q6 q7 q2)))
                                               have q75 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                                               have q77 := fun (q1 : ¬0 < q3) => have q66 := (fun (q64 : ¬Tropic.Good q6 true true (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ _) q64)) :);
                                                 have q67 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q16 9 _ 13 rfl rfl) (Classical.byContradiction q66) :); have q68 := (Tropic.Lin.plus _ _ _ _ _ q63 (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 13 9))) q67 :); have q72 := (fun (q62 : ¬Tropic.Promo q6 true q7 q13) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q6 q16 0 q13 13 rfl rfl) q62 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q69 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q18) :); (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 13 6))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q70) 0 (@Tropic.checked q6 q16 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _
                                                 (Classical.byContradiction q72) :); have q74 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q13 13 rfl rfl) q73 q10
                                                 (Tropic.Mag.twoMark q6 (Scale.v z.G)) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) q61
                                                 (Tropic.Step.cmp_link _ q12 _ _ q73 q10) _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
                                               exact Classical.byContradiction q77)

theorem dim_booth : (z.booth m).dim = z.G.res z.width := by
  apply mul_left_cancel₀ z.pad_pos_res.ne'
  rw [dims_booth,dim_hall,volume_eq,Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 : (Hy ℝ) := hnatCast (pad z)
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Step.one q5
                                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                       let q10 := width z
                                                       have q11 := @Iff.mp (1 ≤ q10) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 q10)) (Tropic.Op.leSub q5 q6 q10) (@And.left _ _ (@And.right _ _ (@dimensions z qi1)))
                                                       let q12 := q2 * q10
                                                       let q13 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q10)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                         (fun h => q12) fun h => volume z) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q6 q10) fun h => Tropic.Op.sub q5 (volume z) q12)) }
                                                       have q14 := Tropic.spot_intro q5 q13 5 (Tropic.Op.sub q5 q6 q10) 13 rfl rfl
                                                       have q18 := fun (q9 : ¬Tropic.Promo q5 true q6 q10) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (@Tropic.Lin.ofNotPromo q5 _ q6 _ q10 _
                                                         (@Tropic.spot_intro q5 _ 2 q10 13 rfl rfl) q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 q11) :);
                                                         have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) q10 _
                                                         (@Tropic.spot_intro q5 _ 2 q10 13 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 q10))) _ q15 :);
                                                         (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q16 0 (@Tropic.checked q5 q13 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                       have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
                                                       let q20 := Tropic.Step.two q5
                                                       have q25 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                                       have q27 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 13 rfl rfl) q12 _
                                                         (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                                       have q29 := And.left (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                                       have q30 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (volume z) q12)) (Tropic.Op.eqSub q5 (volume z) q12) q29
                                                       have q31 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 6 _ 13 rfl rfl) (Tropic.Step.of_zero _ _ false q30)
                                                       have q36 := fun (q34 : ¬Tropic.Good q5 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.sign_cover _ _ q34)
                                                       have q37 := Tropic.Step.prod_sign q5 q2 q10 q12 rfl false false (trop_hnatCast (pad z)) (Classical.byContradiction q36)
                                                       have q45 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                       have q47 := fun (q1 : ¬Scale.Mod z.G q2) => have q21 := (Tropic.Step.prod_nz q5 q2 q10 q12 rfl (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (Tropic.Step.cmp_link _ q20 _ _ q19 q8) :);
                                                         have q22 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl)
                                                         (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12) q21 :); have q23 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q22) :); have q24 := (Tropic.Mag.plus _ _ _ _
                                                         (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl))) _ q23 :); have q39 := (fun (q33 : Tropic.Good q5 true true q12) =>
                                                         Tropic.Step.prod_nz q5 q2 q10 q12 rfl (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) (Tropic.Step.cmp_link _ q20 _ _ q19 q8) (Tropic.Step.sign_zero _ _ q37 q33) :); have q41 := (fun
                                                         (q26 : ¬Tropic.Promo q5 true q12 (volume z)) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) q26 :);
                                                         have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 6)) q31 :); (Tropic.Lin.finish q5 q13 true q12 true
                                                         (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                         (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot
                                                         (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q32) 0 (@Tropic.checked q5 q13 _ 13 rfl rfl) q39 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _
                                                         (Classical.byContradiction q41) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q25
                                                         (Tropic.Step.cmp_link _ q20 _ _ q42 q21) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q5 q13 _ _
                                                         (@Tropic.Mag.weak q5 q13 _ q20 q6 _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 2 q10 13 rfl rfl) q19 q8 (@Tropic.Mag.twoMark q5 _)) _
                                                         (@Tropic.Mag.weak q5 q13 _ q20 q12 _ (Tropic.spot_intro q5 q13 3 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 (volume z) 13 rfl rfl) q42 q21 (@Tropic.Mag.twoMark q5 _))) :);
                                                         have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 13 rfl rfl) q1 q8 _
                                                         (Tropic.Mag.plus _ _ _ _ q24 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
                                                       exact Classical.byContradiction q47)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1
                                                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                  let q5 := Tropic.Step.one q4
                                                                                                  have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                  let q9 := Tropic.Step.two q4
                                                                                                  let q10 := hnatCast (pad z) * width z
                                                                                                  let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => width z)
                                                                                                                                     fun h => hnatCast (pad z))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q10) fun h => volume z)
                                                                                                    (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q5 (hnatCast (pad z))) fun h => Tropic.Op.sub q4 (volume z) q10)) }
                                                                                                  have q12 := Tropic.spot_intro q4 q11 5 (Tropic.Op.sub q4 q5 (hnatCast (pad z))) 13 rfl rfl
                                                                                                  have q13 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (pad z))) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (hnatCast (pad z))))
                                                                                                    (Tropic.Op.leSub q4 q5 (hnatCast (pad z))) (@And.left _ _ (@dimensions z qi1))
                                                                                                  have q14 := Tropic.spot_intro q4 q11 2 (hnatCast (pad z)) 13 rfl rfl
                                                                                                  have q18 := fun (q8 : ¬Tropic.Cmp q4 q9 q5 (hnatCast (pad z))) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                    (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _
                                                                                                    (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q5 _
                                                                                                    (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q15 :);
                                                                                                    (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 13 5))))) q16 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                                  have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q7
                                                                                                  have q25 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                                                                                  have q27 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _
                                                                                                    (@Tropic.spot_intro q4 q11 6 _ 13 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4
                                                                                                    (volume z) 13 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                                                                                  have q29 := And.left (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                                                                                                  have q30 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (volume z) q10)) (Tropic.Op.eqSub q4 (volume z) q10) q29
                                                                                                  have q31 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q11 6 _ 13 rfl rfl) q30
                                                                                                  have q38 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                                                                  have q40 := fun (q1 : ¬Scale.Mod z.G (width z)) => have q20 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (width z) q5 q1 :);
                                                                                                    have q21 := (Tropic.Step.prod_nz q4 (hnatCast (pad z)) (width z) q10 rfl q19 q20 :); have q22 := (Tropic.Mag.ofMul _ _ _ _ q14 _ _
                                                                                                    (Tropic.spot_intro q4 q11 1 (width z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                                                    (fixed ℝ)) q10) q21 :); have q23 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q22) :);
                                                                                                    have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                                                                                                    (@Tropic.spot_intro q4 _ 0 q5 13 rfl rfl))) _ q23 :); have q34 := (fun (q26 : ¬Tropic.Cmp q4 q9 q10 (volume z)) =>
                                                                                                    have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl) q26 :);
                                                                                                    have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 6)) q31 :);
                                                                                                    (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q32) 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q21 :) :);
                                                                                                    have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q21 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) q25 q35 (Tropic.Mag.rootMark q4
                                                                                                    (Scale.v z.G)) :); have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q9 q5 _
                                                                                                    (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ q14 (Classical.byContradiction q18) q7 (@Tropic.Mag.twoMark q4 _)) _
                                                                                                    (@Tropic.Mag.weak q4 q11 _ q9 q10 _ (Tropic.spot_intro q4 q11 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (volume z) 13 rfl rfl)
                                                                                                    (Classical.byContradiction q34) q21 (@Tropic.Mag.twoMark q4 _))) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q4 q11 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (width z) 13 rfl rfl) q1 q7 _
                                                                                                    (Tropic.Mag.plus _ _ _ _ q24 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                                                  exact Classical.byContradiction q40))]

theorem solo_epi (j) : (z.solo m j).Surjective := fun _ _ => ⟨_,z.solo_return m j _⟩

theorem return_mono (j) : (z.returnTo m j).Injective := by
  intro s x y h
  have := congrArg (fun x => z.solo m j x) h
  simpa using this

end OAI.NumberTheory.EllipticRank.Casting.Performance
