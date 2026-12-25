-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Cut

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open HX HX.Knobs

section
variable {G : Scale} {S : Sig G} {M : HX G S} {a b : S.Wire}

private theorem shear_zero (U : M.Zone a) (f : S.Arr a b) :
    (U.prod ⊥).image ((fst a b).pair (f.comp (fst a b) - snd a b)) =
      U.image ((Knobs.id _).pair f) := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,Pin.exists_pair]

private theorem ker_proj (U : M.Zone a) (f : S.Arr a b) :
    ((U.image ((Knobs.id _).pair f)).ker (snd a b)).image (fst a b) = U.ker f := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
end

def reflect {g : Grid} {a b : Shape g} (f : a.Hom b) :
    (a.prod b).Iso (a.prod b) :=
  let r := (LinearMap.fst ..).prod (f.comp (LinearMap.fst ..) - LinearMap.snd ..)
  have inv (x) : r (r x) = x := Prod.ext rfl (sub_sub_cancel ..)
  { __ := r
    invFun := r
    left_inv := inv
    right_inv := inv }

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch

open HX

variable (x : Batch a) (f : z.sig.Arr a b)

/-- Graph batch via padding then wiring isomorphism (reflection). -/
def chart : Batch (prod a b) :=
  Transfer.Prog.read ((ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2 // Shape.vol
                               (delta% ρ.1).2 ≤ Nat.cast (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M }) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun
    (ρ : (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2 // Shape.vol (delta% ρ.1).2 ≤ Nat.cast
                  (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M }) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) => Bundle (Catalog.tokens
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).C) (Shape.prod (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun
    (ρ : (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2 // Shape.vol (delta% ρ.1).2 ≤ Nat.cast
                  (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M }) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) => Bundle.turn (Bundle.prod (delta% (delta% (delta% ρ.1).1).2) (Coin.batch
    (Coin.pad (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) hpb0.fst
       exact Stamp.pad._proof_1 (⟨⟨⟨PUnit.unit, hpb0.fst.val.fst.fst.fst.snd⟩, hpb0.fst.val.fst.snd⟩, q1⟩)))) : ∀ (ρ : (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2 // Shape.vol (delta% ρ.1).2 ≤ Nat.cast (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M }) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)), @LE.le ℝ _ (@Shape.vol (@Inv.Palette.g (@Frame.toPalette ((delta% (delta% (delta% (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) => @LE.le Real Real.instLE (@Shape.vol (delta% (delta% ρ.1).2).g (delta% ρ.2)) (@Nat.cast Real Real.instNatCast (delta% (delta% ρ.1).2).s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% ρ.1).2).1).1).2)))) ((delta% (delta% (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) => @LE.le Real Real.instLE (@Shape.vol (delta% (delta% ρ.1).2).g (delta% ρ.2)) (@Nat.cast Real Real.instNatCast (delta% (delta% ρ.1).2).s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% ρ.1).2).1).2))) (@Nat.cast ℝ _ (@Inv.Scale.M (@Inv.Palette.s (@Frame.toPalette ((delta% (delta% (delta% (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) => @LE.le Real Real.instLE (@Shape.vol (delta% (delta% ρ.1).2).g (delta% ρ.2)) (@Nat.cast Real Real.instNatCast (delta% (delta% ρ.1).2).s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (delta% ρ.2).g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% ρ.1).2).1).1).2))))))) ρ)))) (reflect (delta% ρ.2))) (Transfer.Prog.push { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2 // Shape.vol (delta% ρ.1).2 ≤ Nat.cast (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M } (fun (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2 // Shape.vol (delta% ρ.1).2 ≤ Nat.cast (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M }) => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (Input.Map z a b) (Transfer.Prog.assumeProof ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2) => Shape.vol (delta% ρ.1).2 ≤ Nat.cast (delta% (delta% (delta% (delta% ρ.1).1).1).2).s.M) (Input.sz z b ≤ Input.M z) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => Bundle (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C) (delta% ρ.1).2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact _root_.id (@Stamp.pad._proof_2 z b)))) f) (batches (prod a b)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Input.shapes z
       have q46 := _root_.id (@Stamp.pad._proof_2 z b)
       have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q55 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q53 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
         (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q12 :); have q52 := (fun (q14 : Reidx q8.stage)
         (q15 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q14.run i)))).C) (q5 (q8.run (q14.run i)))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _
         (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q8) q14))
         (@Rep.reidx _ q7 _ b.val q9 q10 q14)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q9 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) q17 :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :);
         have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q8.run (q14.run i)))).s.M) q18 q20 :);
         have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q50 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Shape.vol (q9 (q14.run (q23.run i))) ≤ Nat.cast (q2 (q4.run (q8.run (q14.run
         (q23.run i))))).s.M) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run
         (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q14) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q14.run (q23.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q14.run (q23.run i))) q28 (@Rep.reidx _ q7 _ b.val _
         (@Rep.reidx _ q7 _ b.val q9 q10 q14) q23) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q29 :); have q48 := (fun (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run
         (q14.run (q23.run (q31.run i))))) (q9 (q14.run (q23.run (q31.run i))))) (q33 : Rep q31.stage f q32) => have q35 := (fun (q34 : ShelfModel.Sample) => q24 (q31.run q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q23.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ z.f _ q25 q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q14.run (q23.run (q31.run i))))) q36 (Rep.reidx q27 q31) :); have q38 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q14) q23) q31 :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q14.run (q23.run (q31.run i)))) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2)
         (batches a) _ x _ (fun i => q15 (q23.run (q31.run i))) q39 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q15 q16 q23) q31) :); have q41 := (@Transfer.Prog.models_assumeProof q31.stage
         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) (Transfer.Prog.push
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) (_root_.id (@Stamp.pad._proof_2 z b)) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q23.run (q31.run i)))))⟩, q5 (q8.run (q14.run (q23.run (q31.run i))))⟩, q9 (q14.run (q23.run (q31.run i)))⟩, q15 (q23.run (q31.run i))⟩) q35 q40 :);
         have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q32 q41 q33 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _
         (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q36 (Rep.reidx q27 q31)) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i =>
         Shape.prod (q5 (q8.run (q14.run (q23.run (q31.run i))))) (q9 (q14.run (q23.run (q31.run i))))) q36 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q44 :);
         have q47 := (@Transfer.Prog.fits q31.stage ((ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                              (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.1.1.2.C)
         (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ => Bundle.turn (Bundle.prod ρ.1.1.2 (Coin.batch (Coin.pad ρ.1.1.1.1.1.2 ρ.1.1.1.2 (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, ρ.1.1.1.1.1.2⟩, ρ.1.1.1.2⟩, ρ.1.2⟩)))) (reflect ρ.2))
         (Transfer.Prog.push { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M } (fun
         (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b)
         (Transfer.Prog.assumeProof ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun
         (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) (Transfer.Prog.push
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) q7
         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) q46) f) (batches (prod a b)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q23.run (q31.run i)))))⟩, q5
         (q8.run (q14.run (q23.run (q31.run i))))⟩, q9 (q14.run (q23.run (q31.run i)))⟩, q15 (q23.run (q31.run i))⟩, q24 (q31.run i)⟩, q32 i⟩) q42 q45 :); (Transfer.doneBase q31.stage _ q47 :) :); (Transfer.discharge _ _
         (Input.Map z a b) _ _ q30 q48 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z b)) _ q22 q50 :) :); (Transfer.discharge _ _ (batches a) _ _ q13 q52 :) :); (Transfer.discharge _ _ q7 _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q53 :) :); (Transfer.discharge _ _ q7 _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q57 :)
       exact Transfer.doneClose _ _ q59))

theorem legal_chart : Legal (@chart z) := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → (Input.sig z).Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                               (x_1 : NSA.Obj.El ↑J_1 → (Input.sig z).Wire) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Batch (x (ieval r (ieval r_1 j))))
                                               (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → (Input.sig z).Arr (x (ieval r (ieval r_1 (ieval r_2 j)))) (x_1 (ieval r_1
                                               (ieval r_2 j)))) (a : Plot x_3) => Transfer.Prog.plot_read
                                               ((ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                         (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun
                                               (ρ : (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                             (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) => Bundle (Catalog.tokens ρ.1.1.1.1.1.2.C)
                                               (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun (ρ : (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                                                                      (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) => Bundle.turn (Bundle.prod ρ.1.1.2
                                               (Coin.batch (Coin.pad ρ.1.1.1.1.1.2 ρ.1.1.1.2 ((fun
                                               (ρ : (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                             (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) => Stamp.pad._proof_1
                                               ⟨⟨⟨PUnit.unit, ρ.1.1.1.1.1.2⟩, ρ.1.1.1.2⟩, ρ.1.2⟩) ρ)))) (reflect ρ.2))
                                               (Transfer.Prog.plot_push { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M } (fun
  (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M }) => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_assumeProof
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
  (Catalog.tokens ρ.1.1.2.C) ρ.1.2) => Shape.vol ρ.1.2 ≤ ↑ρ.1.1.1.2.s.M) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun
  (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
  Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)

@[simp] theorem depth_chart : (x.chart f).depth = x.depth := by
  have e : (x.chart f).depth = (x.pair (pad b)).depth := by (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1)
                                                               (capture_3 : Shape.vol capture_2 ≤ Nat.cast capture.s.M) (f : Shape.Hom capture_1 capture_2) (capture_4 : Shape.vol capture_2 ≤ Nat.cast capture.s.M), dmax capture (Bundle.turn
                                                               (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (chart._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture_1⟩, capture_2⟩, x⟩, capture_3⟩, f⟩)))) (reflect f)).l = dmax capture
                                                               (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, capture_2⟩, capture_4⟩)))).l from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := fixed Frame
                                                                let q8 := Input.shapes z
                                                                let q87 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a)
                                                                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) x
                                                                have q92 := _root_.id (@Stamp.pad._proof_2 z b)
                                                                have q105 := fun (q50 : ShelfModel.Stage) => have q103 := (fun (q51 : ShelfModel.Sample → Frame) (q52 : Rep q50 z.f q51) => have q101 := (fun (q53 : Reidx q50)
                                                                  (q54 : (i : ShelfModel.Sample) → Shape (q51 (q53.run i)).g) (q55 : Rep q53.stage a.val q54) => have q99 := (fun (q56 : Reidx q53.stage) (q57 : (i : ShelfModel.Sample) → Shape
                                                                  (q51 (q53.run (q56.run i))).g) (q58 : Rep q56.stage b.val q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q51 (q53.run (q56.run i)))
                                                                  (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q52 q53) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q54
                                                                  (q56.run i)) q59 (@Rep.reidx _ q8 _ a.val q54 q55 q56) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q60 :);
                                                                  have q98 := (fun (q62 : Reidx q56.stage) (q63 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q51 (q53.run (q56.run (q62.run i)))).C) (q54 (q56.run (q62.run i))))
                                                                  (q64 : Rep q62.stage x q63) => have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q52 q53) q56) q62))
                                                                  (@Rep.reidx _ q8 _ b.val q57 q58 q62)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q57 (q62.run i)))
                                                                  (@Transfer.Prog.models_empty q62.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q51 (q53.run (q56.run
                                                                  (q62.run i)))).s.M) q66 (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                                  (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q52 q53) q56) q62))) :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                  ρ.1.2 ≤ ρ.2) _ _ q67 :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q52 q53) q56) q62 :); have q96 := (fun (q69 : Reidx q62.stage)
                                                                  (q70 : ∀ (i : ShelfModel.Sample), Shape.vol (q57 (q62.run (q69.run i))) ≤ Nat.cast (q51 (q53.run (q56.run (q62.run (q69.run i))))).s.M) =>
                                                                  have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q51 (q53.run (q56.run (q62.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage)
                                                                  (Rep.reidx q71 q69) :); have q73 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q54 q55 q56) q62) q69 :); have q74 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q54 (q56.run (q62.run (q69.run i)))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _
                                                                  (fun i => q57 (q62.run (q69.run i))) q74 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q57 q58 q62) q69) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  Shape.Hom ρ.1.2 ρ.2) _ _ q75 :); have q94 := (fun (q77 : Reidx q69.stage) (q78 : (i : ShelfModel.Sample) → Shape.Hom (q54 (q56.run (q62.run (q69.run (q77.run i))))) (q57
                                                                  (q62.run (q69.run (q77.run i))))) (q79 : Rep q77.stage f q78) => have q81 := (fun (q80 : ShelfModel.Sample) => q70 (q77.run q80) :); have q82 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Frame) q4 _ z.f _ (fun i => q51 (q53.run (q56.run (q62.run (q69.run (q77.run i)))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ z.f _
                                                                  (Rep.reidx q71 q69) q77) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q54 (q56.run (q62.run (q69.run (q77.run i))))) q82
                                                                  (Rep.reidx q73 q77) :); have q84 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q57 q58 q62) q69) q77 :); have q85 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q57 (q62.run (q69.run (q77.run i)))) q83 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                                                  (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q63 (q69.run (q77.run i))) q85 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q63 q64 q69) q77) :);
                                                                  have q88 := (@Transfer.Prog.models_assumeProof q77.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2)
                                                                  (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) q87 (_root_.id (@Stamp.pad._proof_2 z b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q51 (q53.run (q56.run
                                                                  (q62.run (q69.run (q77.run i)))))⟩, q54 (q56.run (q62.run (q69.run (q77.run i))))⟩, q57 (q62.run (q69.run (q77.run i)))⟩, q63 (q69.run (q77.run i))⟩) q81 q86 :);
                                                                  have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q78 q88 q79 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Shape ρ.2.g) q8 _ ((prod a b).val) _ (fun i => Shape.prod (q54 (q56.run (q62.run (q69.run (q77.run i))))) (q57 (q62.run (q69.run (q77.run i))))) q82
                                                                  (@Transfer.Prog.rep_read _ _ _ _ _ q8 (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q82
                                                                  (Rep.reidx q73 q77)) q84)) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q90 :); have q93 := (@Transfer.Prog.fits q77.stage
                                                                  ((ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                                            (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.1.1.2.C)
                                                                  (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ => Bundle.turn (Bundle.prod ρ.1.1.2 (Coin.batch (Coin.pad ρ.1.1.1.1.1.2 ρ.1.1.1.2 (Stamp.pad._proof_1
                                                                  ⟨⟨⟨PUnit.unit, ρ.1.1.1.1.1.2⟩, ρ.1.1.1.2⟩, ρ.1.2⟩)))) (reflect ρ.2))
                                                                  (Transfer.Prog.push { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                                                          (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M } (fun
                                                                  (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) =>
                                                                  Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) (Transfer.Prog.assumeProof ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle
                                                                  (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) =>
                                                                  Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) q87 q92) f) (batches (prod a b)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q51 (q53.run (q56.run (q62.run (q69.run
                                                                  (q77.run i)))))⟩, q54 (q56.run (q62.run (q69.run (q77.run i))))⟩, q57 (q62.run (q69.run (q77.run i)))⟩, q63 (q69.run (q77.run i))⟩, q70 (q77.run i)⟩, q78 i⟩) q89 q91 :);
                                                                  (Transfer.doneBase q77.stage _ q93 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q76 q94 :) :); (Transfer.dischargeProof _ _ _ (_root_.id
                                                                  (@Stamp.pad._proof_2 z b)) _ q68 q96 :) :); (Transfer.discharge _ _ (batches a) _ _ q61 q98 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q50 q4 _ z.f q51 q52 q53))) q99 :) :); (Transfer.discharge _ _ q8 _ _
                                                                  (@Transfer.Prog.rep_readType q50 _ _ _ _ (@Transfer.Prog.models_push q50 (PUnit.{1}) _ q4 _ z.f _ q51 (@Transfer.Prog.models_empty q50) q52)) q101 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 2) Frame) q103 :)
                                                                have q143 := fun (q1 : ShelfModel.Stage) => have q141 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q139 := (fun (q5 : Reidx q1)
                                                                  (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g) (q7 : Rep q5.stage a.val q6) => have q137 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2
                                                                  (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i)))
                                                                  (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
                                                                  (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q136 := (fun
                                                                  (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q9.run (q15.run i)))).C) (q6 (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) =>
                                                                  have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q9) q15)) (@Rep.reidx _ q8 _ b.val q10 q11 q15)) :);
                                                                  have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q10 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q18 :);
                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
                                                                  (Rep.reidx q3 q5) q9) q15) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                  (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run i)))).s.M) q19 q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :);
                                                                  have q134 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q24.run i))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run
                                                                  (q24.run i))))).s.M) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                                                                  (fun i => q2 (q5.run (q9.run (q15.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
                                                                  (@Rep.reidx _ q8 _ a.val q6 q7 q9) q15) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run
                                                                  (q24.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run i))) q29 (@Rep.reidx _ q8 _ b.val _
                                                                  (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q30 :); have q132 := (fun (q32 : Reidx q24.stage)
                                                                  (q33 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q15.run (q24.run (q32.run i))))) (q10 (q15.run (q24.run (q32.run i))))) (q34 : Rep q32.stage f q33) =>
                                                                  have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage)
                                                                  (@Rep.reidx _ q4 _ z.f _ q26 q32) :); have q36 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24) q32 :);
                                                                  have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run i)))) q35 q36 :);
                                                                  have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _
                                                                  (fun i => Shape.vol (q10 (q15.run (q24.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                  (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run (q24.run (q32.run i)))))).s.M) q39 (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ q35) :);
                                                                  have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q130 := (fun (q42 : Reidx q32.stage) (q43 : ∀ (i : ShelfModel.Sample), Shape.vol (q10
                                                                  (q15.run (q24.run (q32.run (q42.run i))))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))).s.M) => have q44 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ z.f _
                                                                  (@Rep.reidx _ q4 _ z.f _ q26 q32) q42) :); have q45 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ q28 q32) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) q44 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run (q42.run i))))) q46 (@Rep.reidx _ q8 _ b.val _ q36 q42) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (Input.pairShape._proof_1 z a.val b.val) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((prod a b).val) _ (fun i => Shape.prod (q6 (q9.run
                                                                  (q15.run (q24.run (q32.run (q42.run i)))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))) q44 q48 :); have q107 := (fun (q106 : ShelfModel.Sample) => q25 (q32.run
                                                                  (q42.run q106)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) q44 q45 :);
                                                                  have q109 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run (q42.run i))))) q108 (Rep.reidx q36 q42) :);
                                                                  have q110 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q24) q32) q42 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Bundle
                                                                  (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q16 (q24.run (q32.run (q42.run i)))) q109 q110 :); have q112 := (@Transfer.Prog.models_assumeProof q42.stage
                                                                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M)
                                                                  (Input.sz z b ≤ Input.M z) q87 q92 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q6 (q9.run (q15.run (q24.run (q32.run
                                                                  (q42.run i)))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q16 (q24.run (q32.run (q42.run i)))⟩) q107 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ (fun i => q33 (q42.run i)) q112 (@Rep.reidx _ _ _ f q33 q34 q42) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (Transfer.doneClose _ _ q105) _ q113 :); have q115 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                                                                  (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                  Frame) q4 Transfer.Prog.empty z.f) (prod a b).val) (chart x f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, Shape.prod (q6 (q9.run
                                                                  (q15.run (q24.run (q32.run (q42.run i)))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))⟩) (fun (i : ShelfModel.Sample) => Bundle.turn (Bundle.prod (q16 (q24.run (q32.run
                                                                  (q42.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i))))) (Stamp.pad._proof_1
                                                                  ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Sigma.mk (β := fun
                                                                  (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g)
                                                                           (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom
                                                                  (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape
                                                                  (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
                                                                  (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape
                                                                  (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i)))))))) (q6 (q9.run (q15.run
                                                                  (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))) (q16 (q24.run (q32.run (q42.run i)))), q25 (q32.run (q42.run i))⟩ (q33
                                                                  (q42.run i))).1.1.1.1.1.2) (Sigma.mk (β := fun (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle
                                                                                                                          (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                                                                                                                          (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom
                                                                  (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape
                                                                  (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
                                                                  (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape
                                                                  (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i)))))))) (q6 (q9.run (q15.run
                                                                  (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))) (q16 (q24.run (q32.run (q42.run i)))), q25 (q32.run (q42.run i))⟩ (q33
                                                                  (q42.run i))).1.1.1.2, (Sigma.mk (β := fun (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle
                                                                                                                      (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                                                                                                                      (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom
                                                                  (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape
                                                                  (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
                                                                  (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape
                                                                  (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i)))))))) (q6 (q9.run (q15.run
                                                                  (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))) (q16 (q24.run (q32.run (q42.run i)))), q25 (q32.run (q42.run i))⟩ (q33
                                                                  (q42.run i))).1.2⟩)))) (reflect (q33 (q42.run i)))) q49 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z (prod a b) (chart x f)) _ q115 :);
                                                                  have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.pad._proof_3 z b) _ (@Transfer.Prog.models_assumeProof _ _ _ _ _ (@Stamp.pad._proof_2 z b) _ q43
                                                                  (@Transfer.Prog.models_push _ _ _ q8 _ b.val _ _ q44 (Rep.reidx q36 q42))) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10
                                                                  (q15.run (q24.run (q32.run (q42.run i))))) q44 (Rep.reidx q36 q42) :); have q119 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
                                                                  (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                  Frame) q4 Transfer.Prog.empty z.f) b.val) (Stamp.pad b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10 (q15.run (q24.run
                                                                  (q32.run (q42.run i))))⟩) (fun i => Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))
                                                                  (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q43 i⟩)) q118 q117 :);
                                                                  have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (Stamp.pad b)) _ q119 :); have q121 := (@Transfer.Prog.models_push q42.stage
                                                                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2)
                                                                  (batches b) q87 (pad b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))⟩, q10
                                                                  (q15.run (q24.run (q32.run (q42.run i))))⟩, q16 (q24.run (q32.run (q42.run i)))⟩) (fun i => Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run
                                                                  (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10
                                                                  (q15.run (q24.run (q32.run (q42.run i))))⟩, q43 i⟩))) q111 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z a b x (pad b)) _ q121 :);
                                                                  have q123 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b))
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (prod a b).val) (pair x
                                                                  (pad b)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, Shape.prod (q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) (q10
                                                                  (q15.run (q24.run (q32.run (q42.run i)))))⟩) (fun i => Bundle.prod (q16 (q24.run (q32.run (q42.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run
                                                                  (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10
                                                                  (q15.run (q24.run (q32.run (q42.run i))))⟩, q43 i⟩)))) q49 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@depth._proof_1 z (prod a b) (pair x (pad b))) _ q123 :);
                                                                  have q125 := (Transfer.tr_eq _ _ (depth (chart x f)) (depth (pair x (pad b))) _ _ q116 q124 :); have q128 := (fun (q126 : ShelfModel.Sample) => q0 _ (q6 (q9.run (q15.run
                                                                  (q24.run (q32.run (q42.run q126)))))) _ (q16 (q24.run (q32.run (q42.run q126)))) (q25 (q32.run (q42.run q126))) (q33 (q42.run q126)) (q43 q126) :);
                                                                  (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q125 q128) :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z b)) _ q41 q130 :) :);
                                                                  (Transfer.discharge _ _ (Input.Map z a b) _ _ q31 q132 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (_root_.id (@Stamp.pad._proof_2 z b))) _ q23 q134 :) :);
                                                                  (Transfer.discharge _ _ (batches a) _ _ q14 q136 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q137 :) :); (Transfer.discharge _ _ q8 _ _
                                                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q139 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q141 :)
                                                                exact Transfer.doneClose _ _ q143); clear x f depth_chart; intro capture capture capture x capture f capture); rfl
  rw [e,depth_pair,depth_pad,max_eq_left x.depth_nn]

set_option maxHeartbeats 4000000 in
theorem Ready.chart {x : Batch a} (h : x.Ready) (f : z.sig.Arr a b) :
    (x.chart f).Ready :=
  (h.pair (pad_ready b)).project (by
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle (Catalog.tokens capture.C) capture_1} (capture_3 capture_4 : Shape.vol capture_2 ≤ Nat.cast capture.s.M)
       (f : Shape.Hom capture_1 capture_2), ∃ f_1, Ctx.Project (Bundle.ctx (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, capture_2⟩, capture_3⟩))))) (Bundle.ctx (Bundle.turn
       (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (chart._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture_1⟩, capture_2⟩, x⟩, capture_4⟩, f⟩)))) (reflect f))) f_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        have q41 := @stage._proof_1 z (prod a b) (Batch.pair x (pad b))
        let q53 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        let q59 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
          (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q53 a.val) b.val) x
        have q109 := _root_.id (@Stamp.pad._proof_2 z b)
        have q120 := fun (q64 : ShelfModel.Stage) => have q118 := (fun (q65 : ShelfModel.Sample → Frame) (q66 : Rep q64 z.f q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q65
          (@Transfer.Prog.models_empty q64) q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q67 :); have q117 := (fun (q69 : Reidx q64) (q70 : (i : ShelfModel.Sample) → Shape (q65 (q69.run i)).g)
          (q71 : Rep q69.stage a.val q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q69.run i)) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q66 q69) :);
          have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q72 :); have q116 := (fun (q74 : Reidx q69.stage) (q75 : (i : ShelfModel.Sample) → Shape (q65 (q69.run (q74.run i))).g) (q76 : Rep q74.stage b.val q75) =>
          have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q69.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q66 q69) q74) :); have q78 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q70 (q74.run i)) q77 (@Rep.reidx _ q8 _ a.val q70 q71 q74) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q78 :); have q115 := (fun
          (q80 : Reidx q74.stage) (q81 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q65 (q69.run (q74.run (q80.run i)))).C) (q70 (q74.run (q80.run i)))) (q82 : Rep q80.stage x q81) => have q83 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.vol._proof_1 z b.val) _ (@Transfer.Prog.models_push _ _ _ q8 q53 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx
          (Rep.reidx q66 q69) q74) q80)) (@Rep.reidx _ q8 _ b.val q75 q76 q80)) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q75 (q80.run i)))
          (@Transfer.Prog.models_empty q80.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q65 (q69.run (q74.run (q80.run i)))).s.M) q84
          (@Transfer.Prog.rep_read _ _ _ _ q53 _ (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q66 q69) q74) q80))) :);
          have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q85 :); have q89 := (Rep.reidx (Rep.reidx (Rep.reidx q66 q69) q74) q80 :); have q113 := (fun (q87 : Reidx q80.stage) (q88 : ∀ (i : ShelfModel.Sample), Shape.vol
          (q75 (q80.run (q87.run i))) ≤ Nat.cast (q65 (q69.run (q74.run (q80.run (q87.run i))))).s.M) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q69.run (q74.run (q80.run (q87.run i)))))
          (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q89 q87) :); have q91 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q70 q71 q74) q80) q87 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ a.val _ (fun i => q70 (q74.run (q80.run (q87.run i)))) q90 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q75 (q80.run (q87.run i))) q92
          (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q75 q76 q80) q87) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q93 :); have q111 := (fun (q95 : Reidx q87.stage)
          (q96 : (i : ShelfModel.Sample) → Shape.Hom (q70 (q74.run (q80.run (q87.run (q95.run i))))) (q75 (q80.run (q87.run (q95.run i))))) (q97 : Rep q95.stage f q96) => have q99 := (fun (q98 : ShelfModel.Sample) => q88 (q95.run q98) :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q65 (q69.run (q74.run (q80.run (q87.run (q95.run i)))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q89 q87) q95) :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q70 (q74.run (q80.run (q87.run (q95.run i))))) q100 (Rep.reidx q91 q95) :); have q102 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _
          (@Rep.reidx _ q8 _ b.val q75 q76 q80) q87) q95 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q75 (q80.run (q87.run (q95.run i)))) q101 q102 :);
          have q104 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q81 (q87.run (q95.run i))) q103 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q81 q82 q87) q95) :);
          have q105 := (@Transfer.Prog.models_assumeProof q95.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M)
          (Input.sz z b ≤ Input.M z) q59 (_root_.id (@Stamp.pad._proof_2 z b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q65 (q69.run (q74.run (q80.run (q87.run (q95.run i)))))⟩, q70 (q74.run (q80.run (q87.run (q95.run i))))⟩, q75 (q80.run (q87.run
          (q95.run i)))⟩, q81 (q87.run (q95.run i))⟩) q99 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q96 q105 q97 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ ((prod a b).val) _ (fun i => Shape.prod (q70 (q74.run (q80.run (q87.run (q95.run i))))) (q75 (q80.run (q87.run (q95.run i))))) q100 (@Transfer.Prog.rep_read _ _ _ _ _ q8 (Input.pairShape._proof_1 z a.val b.val) _
          (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 q53 _ _ _ q100 (Rep.reidx q91 q95)) q102)) :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q107 :); have q110 := (@Transfer.Prog.fits q95.stage
          ((ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Bundle
          (Catalog.tokens ρ.1.1.1.1.1.2.C) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ => Bundle.turn (Bundle.prod ρ.1.1.2 (Coin.batch (Coin.pad ρ.1.1.1.1.1.2 ρ.1.1.1.2 (Stamp.pad._proof_1
          ⟨⟨⟨PUnit.unit, ρ.1.1.1.1.1.2⟩, ρ.1.1.1.2⟩, ρ.1.2⟩)))) (reflect ρ.2))
          (Transfer.Prog.push { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M } (fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b)
          (Transfer.Prog.assumeProof ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun
          (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) q59 q109) f) (batches (prod a b))
          (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q65 (q69.run (q74.run (q80.run (q87.run (q95.run i)))))⟩, q70 (q74.run (q80.run (q87.run (q95.run i))))⟩, q75 (q80.run (q87.run (q95.run i)))⟩, q81 (q87.run (q95.run i))⟩, q88
          (q95.run i)⟩, q96 i⟩) q106 q108 :); (Transfer.doneBase q95.stage _ q110 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q94 q111 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z b)) _ q86 q113 :) :);
          (Transfer.discharge _ _ (batches a) _ _ q79 q115 :) :); (Transfer.discharge _ _ q8 _ _ q73 q116 :) :); (Transfer.discharge _ _ q8 _ _ q68 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 2) Frame) q118 :)
        have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q143 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q141 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
          (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q140 := (fun (q15 : Reidx q9.stage)
          (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q9.run (q15.run i)))).C) (q6 (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _
          (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q9) q15))
          (@Rep.reidx _ q8 _ b.val q10 q11 q15)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q10 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run i)))).s.M) q19 q21 :);
          have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q138 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q24.run i))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run
          (q24.run i))))).s.M) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q24)) (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24)) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q10 (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run (q24.run i))))).s.M) q27 (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q24))) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q136 := (fun
          (q30 : Reidx q24.stage) (q31 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q24.run (q30.run i)))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run (q24.run (q30.run i)))))).s.M) => have q32 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
          (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q15) q24) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run (q30.run i))))))
          (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q24) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
          (fun i => q6 (q9.run (q15.run (q24.run (q30.run i))))) q33 q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q30.run i)))) q34 (@Rep.reidx _ q8 _ b.val _
          (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24) q30) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q35 :); have q134 := (fun (q37 : Reidx q30.stage)
          (q38 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))) (q39 : Rep q37.stage f q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q9) q15) q24) q30) q37) :); have q42 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24) q30) q37 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))) q40 (@Rep.reidx _ q8 _ a.val _ q32 q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10
          (q15.run (q24.run (q30.run (q37.run i))))) q43 q42 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _
          ((prod a b).val) _ (fun i => Shape.prod (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))) q40 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))) q40 (@Rep.reidx _ q8 _ a.val _ q32 q37) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10
          (q15.run (q24.run (q30.run (q37.run i))))) q47 q42 :); have q49 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q24) q30) q37 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q16 (q24.run (q30.run (q37.run i)))) q48 q49 :); have q52 := (fun (q51 : ShelfModel.Sample) => q25 (q30.run (q37.run q51)) :);
          have q54 := (@Transfer.Prog.models_assumeProof q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z b ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) q8 q53 b.val) (@Stamp.pad._proof_2 z b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩) q52
          (@Transfer.Prog.models_push _ _ _ q8 _ b.val _ _ q40 q42) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.pad._proof_3 z b) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i =>
          q10 (q15.run (q24.run (q30.run (q37.run i))))) q40 q42 :); have q57 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q53 b.val) (Stamp.pad b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩) (fun i =>
          Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10
          (q15.run (q24.run (q30.run (q37.run i))))⟩, q25 (q30.run (q37.run i))⟩)) q56 q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (Stamp.pad b)) _ q57 :);
          have q60 := (@Transfer.Prog.models_push q37.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2)
          (batches b) q59 (pad b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩, q16
          (q24.run (q30.run (q37.run i)))⟩) (fun i => Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run
          (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩, q25 (q30.run (q37.run i))⟩))) q50 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z a b x
          (pad b)) _ q60 :); have q62 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) q8 q53 (prod a b).val) (Batch.pair x (pad b)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, Shape.prod (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))) (q10
          (q15.run (q24.run (q30.run (q37.run i)))))⟩) (fun i => Bundle.prod (q16 (q24.run (q30.run (q37.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run
          (q37.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩, q25 (q30.run (q37.run i))⟩)))) q46 q61 :);
          have q63 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q53 (stage (Batch.pair x (pad b))) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q15.run
          (q24.run (q30.run (q37.run i))))))⟩) (fun i => Bundle.ctx (Bundle.prod (q16 (q24.run (q30.run (q37.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run
          (q37.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩, q25 (q30.run (q37.run i))⟩))))) q40
          (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q62) :); have q122 := (fun (q121 : ShelfModel.Sample) => q31 (q37.run q121) :); have q123 := (@Transfer.Prog.models_assumeProof q37.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) q59 q109 (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q6 (q9.run (q15.run (q24.run (q30.run (q37.run i)))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩, q16 (q24.run (q30.run
          (q37.run i)))⟩) q122 q50 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q38 q123 q39 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q120) _ q124 :); have q126 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q53 (prod a b).val) (Batch.chart x f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, Shape.prod (q6 (q9.run (q15.run (q24.run (q30.run
          (q37.run i)))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))⟩) (fun (i : ShelfModel.Sample) => Bundle.turn (Bundle.prod (q16 (q24.run (q30.run (q37.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run
          (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i))))) (Stamp.pad._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit
          (Sigma.mk (β := fun (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                                       (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom
          (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) =>
          Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i)))))))) (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run
          (q24.run (q30.run (q37.run i)))))) (q16 (q24.run (q30.run (q37.run i)))), q31 (q37.run i)⟩ (q38 i)).1.1.1.1.1.2) (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i)))))))) (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))) (q16 (q24.run (q30.run
          (q37.run i)))), q31 (q37.run i)⟩ (q38 i)).1.1.1.2, (Sigma.mk (β := fun (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle
                                                                                          (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                                                                                          (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom
          (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) =>
          Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i)))))))) (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run
          (q24.run (q30.run (q37.run i)))))) (q16 (q24.run (q30.run (q37.run i)))), q31 (q37.run i)⟩ (q38 i)).1.2⟩)))) (reflect (q38 i))) q46 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z (prod a b)
          (Batch.chart x f)) _ q126 :); have q128 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q53 (stage (Batch.pair x (pad b)))) (stage (Batch.chart x f)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run
          (q24.run (q30.run (q37.run i))))))⟩, Bundle.ctx (Bundle.prod (q16 (q24.run (q30.run (q37.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run
          (q37.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))⟩, q10 (q15.run (q24.run (q30.run (q37.run i))))⟩, q25 (q30.run (q37.run i))⟩))))⟩) (fun (i : ShelfModel.Sample) =>
          Bundle.ctx (Bundle.turn (Bundle.prod (q16 (q24.run (q30.run (q37.run i)))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i))))) (Stamp.pad._proof_1
          (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i)))))))) (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))) (q16 (q24.run (q30.run
          (q37.run i)))), q31 (q37.run i)⟩ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                                                 (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) (q38 i)).1.1.1.1.1.2) (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i)))))))) (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))) (q16 (q24.run (q30.run
          (q37.run i)))), q31 (q37.run i)⟩ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                                                 (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) (q38 i)).1.1.1.2, (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q24.run (q30.run (q37.run i)))))))) (q6 (q9.run (q15.run (q24.run (q30.run (q37.run i))))))) (q10 (q15.run (q24.run (q30.run (q37.run i)))))) (q16 (q24.run (q30.run
          (q37.run i)))), q31 (q37.run i)⟩ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                                                 (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M })
          (q38 i)).1.2⟩ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g // Shape.vol (g := (Frame.toPalette ρ.1.2).g) ρ.2 ≤ Nat.cast (Frame.toPalette ρ.1.2).s.M }))))) (reflect (q38 i)))) q63 q127 :);
          have q129 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q128 :); have q132 := (fun (q130 : ShelfModel.Sample) => @q0 _ (q6 (q9.run (q15.run (q24.run (q30.run (q37.run q130)))))) _ (q16 (q24.run
          (q30.run (q37.run q130)))) (q25 (q30.run (q37.run q130))) (q31 (q37.run q130)) (q38 q130) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q129 q132) :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q36 q134 :) :);
          (Transfer.dischargeProof _ _ _ (_root_.id (_root_.id (@Stamp.pad._proof_2 z b))) _ q29 q136 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z b)) _ q23 q138 :) :); (Transfer.discharge _ _
          (batches a) _ _ q14 q140 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q141 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q143 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q145 :)
        exact Transfer.doneClose _ _ q147); clear x h f; intro capture capture capture x capture capture f); exact ⟨_,.of_reindex (Bundle.turnView ..).symm⟩)

variable (ω : Oracle.Eye) (v : Mode z)

set_option maxHeartbeats 4000000 in
theorem pane_chart (h : x.Ready) :
    (x.chart f).pane ω v (h.chart f) = (x.pane ω v h).image ((Knobs.id _).pair f) := by
  let g := (fst a b).pair (f.comp (fst a b) - snd a b)
  let y := x.pair (pad b)
  have hy : y.Ready := h.pair (pad_ready b)
  refine Eq.trans (Shows.eq ((shows ω v _ _).same ?_) ((y.shows ω v hy).image g)) ?_
  · (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) (capture_3 : Shape.vol capture_2 ≤ Nat.cast capture.s.M) (v : Option capture.K.V)
       (capture_4 : Shape.vol capture_2 ≤ Nat.cast capture.s.M) (f : Shape.Hom capture_1 capture_2), let s := Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, capture_2⟩, capture_3⟩)));
       Mold.Same (Kiln.glass (Bundle.turn (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (chart._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture_1⟩, capture_2⟩, x⟩, capture_4⟩, f⟩)))) (reflect f)) v 0) (Mold.map (Kiln.glass
       (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, capture_2⟩, capture_3⟩)))) v 0) (LinearMap.prod (LinearMap.fst (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig) (f ∘ₗ LinearMap.fst
       (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig - LinearMap.snd (Grid.𝕜 capture.g) capture_1.Sig capture_2.Sig))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        let q19 := Input.sz z b
        let q33 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 b.val
        let q40 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
          (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 a.val) b.val) x
        let q71 : (Input.Reg z) := prod a b
        have q118 := _root_.id (@Stamp.pad._proof_2 z b)
        have q129 := fun (q73 : ShelfModel.Stage) => have q127 := (fun (q74 : ShelfModel.Sample → Frame) (q75 : Rep q73 z.f q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q74
          (@Transfer.Prog.models_empty q73) q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q76 :); have q126 := (fun (q78 : Reidx q73) (q79 : (i : ShelfModel.Sample) → Shape (q74 (q78.run i)).g)
          (q80 : Rep q78.stage a.val q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q74 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q75 q78) :);
          have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q81 :); have q125 := (fun (q83 : Reidx q78.stage) (q84 : (i : ShelfModel.Sample) → Shape (q74 (q78.run (q83.run i))).g) (q85 : Rep q83.stage b.val q84) =>
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q74 (q78.run (q83.run i))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q75 q78) q83) :); have q87 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q79 (q83.run i)) q86 (@Rep.reidx _ q8 _ a.val q79 q80 q83) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q87 :); have q124 := (fun
          (q89 : Reidx q83.stage) (q90 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q74 (q78.run (q83.run (q89.run i)))).C) (q79 (q83.run (q89.run i)))) (q91 : Rep q89.stage x q90) => have q92 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.vol._proof_1 z b.val) _ (@Transfer.Prog.models_push _ _ _ q8 q33 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q89.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx
          (Rep.reidx q75 q78) q83) q89)) (@Rep.reidx _ q8 _ b.val q84 q85 q89)) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => Shape.vol (q84 (q89.run i)))
          (@Transfer.Prog.models_empty q89.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q74 (q78.run (q83.run (q89.run i)))).s.M) q93
          (@Transfer.Prog.rep_read _ _ _ _ q33 _ (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q89.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q75 q78) q83) q89))) :);
          have q95 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q94 :); have q98 := (Rep.reidx (Rep.reidx (Rep.reidx q75 q78) q83) q89 :); have q122 := (fun (q96 : Reidx q89.stage) (q97 : ∀ (i : ShelfModel.Sample), Shape.vol
          (q84 (q89.run (q96.run i))) ≤ Nat.cast (q74 (q78.run (q83.run (q89.run (q96.run i))))).s.M) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q74 (q78.run (q83.run (q89.run (q96.run i)))))
          (@Transfer.Prog.models_empty q96.stage) (Rep.reidx q98 q96) :); have q100 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q79 q80 q83) q89) q96 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ a.val _ (fun i => q79 (q83.run (q89.run (q96.run i)))) q99 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q84 (q89.run (q96.run i))) q101
          (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q84 q85 q89) q96) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q102 :); have q120 := (fun (q104 : Reidx q96.stage)
          (q105 : (i : ShelfModel.Sample) → Shape.Hom (q79 (q83.run (q89.run (q96.run (q104.run i))))) (q84 (q89.run (q96.run (q104.run i))))) (q106 : Rep q104.stage f q105) => have q108 := (fun (q107 : ShelfModel.Sample) => q97
          (q104.run q107) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q74 (q78.run (q83.run (q89.run (q96.run (q104.run i)))))) (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ q4 _ z.f _
          (Rep.reidx q98 q96) q104) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q79 (q83.run (q89.run (q96.run (q104.run i))))) q109 (Rep.reidx q100 q104) :); have q111 := (Rep.reidx
          (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q84 q85 q89) q96) q104 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q84 (q89.run (q96.run (q104.run i)))) q110 q111 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q90 (q96.run (q104.run i))) q112 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q90 q91 q96) q104) :);
          have q114 := (@Transfer.Prog.models_assumeProof q104.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M)
          (q19 ≤ Input.M z) q40 (_root_.id (@Stamp.pad._proof_2 z b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q74 (q78.run (q83.run (q89.run (q96.run (q104.run i)))))⟩, q79 (q83.run (q89.run (q96.run (q104.run i))))⟩, q84 (q89.run (q96.run
          (q104.run i)))⟩, q90 (q96.run (q104.run i))⟩) q108 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q105 q114 q106 :); have q116 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ q71.val _ (fun i => Shape.prod (q79 (q83.run (q89.run (q96.run (q104.run i))))) (q84 (q89.run (q96.run (q104.run i))))) q109 (@Transfer.Prog.rep_read _ _ _ _ _ q8
          (Input.pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 q33 _ _ _ q109 (Rep.reidx q100 q104)) q111)) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q116 :); have q119 := (@Transfer.Prog.fits q104.stage
          ((ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Bundle
          (Catalog.tokens ρ.1.1.1.1.1.2.C) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.2)) (fun ρ => Bundle.turn (Bundle.prod ρ.1.1.2 (Coin.batch (Coin.pad ρ.1.1.1.1.1.2 ρ.1.1.1.2 (Stamp.pad._proof_1
          ⟨⟨⟨PUnit.unit, ρ.1.1.1.1.1.2⟩, ρ.1.1.1.2⟩, ρ.1.2⟩)))) (reflect ρ.2))
          (Transfer.Prog.push { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M } (fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2 // Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M }) => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b)
          (Transfer.Prog.assumeProof ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun
          (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (q19 ≤ Input.M z) q40 q118) f) (batches q71) (fun i =>
          ⟨⟨⟨⟨⟨⟨PUnit.unit, q74 (q78.run (q83.run (q89.run (q96.run (q104.run i)))))⟩, q79 (q83.run (q89.run (q96.run (q104.run i))))⟩, q84 (q89.run (q96.run (q104.run i)))⟩, q90 (q96.run (q104.run i))⟩, q97
          (q104.run i)⟩, q105 i⟩) q115 q117 :); (Transfer.doneBase q104.stage _ q119 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q103 q120 :) :); (Transfer.dischargeProof _ _ _ (_root_.id
          (@Stamp.pad._proof_2 z b)) _ q95 q122 :) :); (Transfer.discharge _ _ (batches a) _ _ q88 q124 :) :); (Transfer.discharge _ _ q8 _ _ q82 q125 :) :); (Transfer.discharge _ _ q8 _ _ q77 q126 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 2) Frame) q127 :)
        let q159 := Arr.comp f (fst a b)
        have q160 := @Input.knobs._proof_5 z a b q71 (fst a b) (q159 - snd a b)
        have q165 := Input.instSubElMap._proof_1 z q71 b q159 (snd a b)
        let q167 := Input.Map z q71 b
        have q199 := fun (q1 : ShelfModel.Stage) => have q197 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q195 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q193 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
          (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q192 := (fun (q15 : Reidx q9.stage)
          (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q9.run (q15.run i)))).C) (q6 (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _
          (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q9) q15))
          (@Rep.reidx _ q8 _ b.val q10 q11 q15)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => Shape.vol (q10 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q18 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :);
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run i)))).s.M) q20 q22 :);
          have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q190 := (fun (q25 : Reidx q15.stage) (q26 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q25.run i))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run
          (q25.run i))))).s.M) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q25.run i)))))
          (@Transfer.Prog.models_empty q25.stage) q27 :); have q29 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q15) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
          (fun i => q6 (q9.run (q15.run (q25.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run i))) q30 (@Rep.reidx _ q8 _ b.val _
          (@Rep.reidx _ q8 _ b.val q10 q11 q15) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q16 (q25.run i)) q31 (@Rep.reidx _ _ _ x q16 q17 q25) :);
          have q35 := (@Transfer.Prog.models_assumeProof q25.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q19 ≤ Input.M z) q34 (@Stamp.pad._proof_2 z b) (fun i => ⟨⟨PUnit.unit, q2
          (q5.run (q9.run (q15.run (q25.run i))))⟩, q10 (q15.run (q25.run i))⟩) q26 (@Transfer.Prog.models_push _ _ _ q8 _ b.val _ _ q28 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q25)) :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.pad._proof_3 z b) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run i))) q28 (@Rep.reidx _ q8 _ b.val _
          (@Rep.reidx _ q8 _ b.val q10 q11 q15) q25) :); have q38 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) q34 (Stamp.pad b) (fun i => ⟨⟨PUnit.unit, q2
          (q5.run (q9.run (q15.run (q25.run i))))⟩, q10 (q15.run (q25.run i))⟩) (fun i => Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run i))))) (q10 (q15.run (q25.run i))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run
          (q25.run i))))⟩, q10 (q15.run (q25.run i))⟩, q26 i⟩)) q37 q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (Stamp.pad b)) _ q38 :); have q41 := (@Transfer.Prog.models_push q25.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches b) q40 (pad b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run
          (q9.run (q15.run (q25.run i))))⟩, q6 (q9.run (q15.run (q25.run i)))⟩, q10 (q15.run (q25.run i))⟩, q16 (q25.run i)⟩) (fun i => Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run i))))) (q10 (q15.run (q25.run i)))
          (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run i))))⟩, q10 (q15.run (q25.run i))⟩, q26 i⟩))) q32 q39 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z a b x (pad b)) _ q41 :);
          have q188 := (fun (q43 : Reidx q25.stage) (q44 : ∀ (i : ShelfModel.Sample), Bundle.prod (q16 (q25.run (q43.run i))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run i)))))) (q10 (q15.run (q25.run (q43.run i))))
          (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run i)))))⟩, q10 (q15.run (q25.run (q43.run i)))⟩, q26 (q43.run i)⟩))) = Bundle.prod (q16 (q25.run (q43.run i))) (Coin.batch (Coin.pad (q2 (q5.run
          (q9.run (q15.run (q25.run (q43.run i)))))) (q10 (q15.run (q25.run (q43.run i)))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run i)))))⟩, q10 (q15.run (q25.run (q43.run i)))⟩, q26
          (q43.run i)⟩)))) => have q186 := (fun (q45 : Reidx q43.stage) (q46 : (i : ShelfModel.Sample) → Option (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run i))))))).K.V) (q47 : Rep q45.stage v q46) => have q48 := (Rep.reidx
          (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q25) q43) q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q25.run
          (q43.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q27 q43) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10
          (q15.run (q25.run (q43.run (q45.run i))))) q49 q48 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i =>
          Shape.vol (q10 (q15.run (q25.run (q43.run (q45.run i)))))) (@Transfer.Prog.models_empty q45.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run
          (q15.run (q25.run (q43.run (q45.run i))))))).s.M) q52 (@Transfer.Prog.rep_read _ _ _ _ q33 _ (Input.M._proof_1 z) _ q49) :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q184 := (fun
          (q55 : Reidx q45.stage) (q56 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q25.run (q43.run (q45.run (q55.run i)))))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run i)))))))).s.M) =>
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run i)))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q27 q43) q45) q55) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run i))))))) q57
          (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _ q29 q43) q45) q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run (q43.run
          (q45.run (q55.run i)))))) q58 (@Rep.reidx _ q8 _ b.val _ q48 q55) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q59 :); have q132 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x q16 q17 q25) q43) q45) q55 :); have q182 := (fun (q61 : Reidx q55.stage) (q62 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q63 : Rep q61.stage f q62) => have q64 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q27 q43) q45) q55) q61 :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (@Transfer.Prog.models_empty q61.stage) q64 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q46 (q55.run (q61.run i))) q65 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q46 q47 q55) q61) :); have q67 := (Rep.reidx
          (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _ q29 q43) q45) q55) q61 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q25.run
          (q43.run (q45.run (q55.run (q61.run i)))))))) q65 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) q68
          (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ q48 q55) q61) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q8 _ q71.val _ (fun i => Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) q66 q70 :); have q131 := (fun
          (q130 : ShelfModel.Sample) => q56 (q61.run q130) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) q65 q67 :);
          have q134 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ q48 q55) q61 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))) q133 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) q135
          (Rep.reidx q132 q61) :); have q137 := (@Transfer.Prog.models_assumeProof q61.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ =>
          Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (q19 ≤ Input.M z) q40 q118 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q6 (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i)))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))⟩) q131 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ q62 q137 q63 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q129) _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ q71.val _ (fun i => Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) q65 q70 :);
          have q141 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q71) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Shape ρ.2.g) q8 q33 q71.val) (chart x f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩) (fun (i : ShelfModel.Sample) => Bundle.turn (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2
          (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape
          (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56 (q61.run i)⟩ (q62 i)).1.1.1.1.1.2) (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56 (q61.run i)⟩ (q62 i)).1.1.1.2, (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56 (q61.run i)⟩ (q62 i)).1.2⟩)))) (reflect (q62 i))) q140 q139 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V)
          (modes z) _ v _ (fun i => q46 (q55.run (q61.run i))) q141 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q46 q47 q55) q61) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@scene._proof_1 z q71 (chart x f) v) _ q142 :);
          have q144 := (@Transfer.Prog.models_push q61.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes v q71) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q33 v) q71.val) (scene (chart x f) v) (fun i => ⟨⟨⟨PUnit.unit, q2
          (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q46 (q55.run (q61.run i))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run
          (q45.run (q55.run (q61.run i)))))))⟩) (fun (i : ShelfModel.Sample) => Kiln.glass (Bundle.turn (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run
          (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Sigma.mk (β := fun (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g)
                                                                                      (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast
                                                                                      (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56 (q61.run i)⟩ (q62 i)).1.1.1.1.1.2) (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56 (q61.run i)⟩ (q62 i)).1.1.1.2, (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56 (q61.run i)⟩ (q62 i)).1.2⟩)))) (reflect (q62 i))) (q46 (q55.run (q61.run i))) (OfNat.ofNat (nat_lit 0))) q72 q143 :); have q146 := (fun
          (q145 : ShelfModel.Sample) => q26 (q43.run (q45.run (q55.run (q61.run q145)))) :); have q147 := (@Transfer.Prog.models_assumeProof q61.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (q19 ≤ Input.M z) q34 (@Stamp.pad._proof_2 z b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q10 (q15.run (q25.run (q43.run
          (q45.run (q55.run (q61.run i))))))⟩) q146 (@Transfer.Prog.models_push _ _ _ q8 q33 b.val _ _ q65 q134) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.pad._proof_3 z b) _ q147 :);
          have q149 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) q65 q134 :); have q150 := (@Transfer.Prog.models_push q61.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) q34 (Stamp.pad b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q10 (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩) (fun i => Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))
          (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q26 (q43.run (q45.run (q55.run
          (q61.run i))))⟩)) q149 q148 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (Stamp.pad b)) _ q150 :); have q152 := (@Transfer.Prog.models_push q61.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches b) q40 (pad b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run
          (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q16 (q25.run
          (q43.run (q45.run (q55.run (q61.run i)))))⟩) (fun i => Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))
          (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q26 (q43.run (q45.run (q55.run
          (q61.run i))))⟩))) q136 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z a b x (pad b)) _ q152 :); have q154 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches q71) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 q71.val) y (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩) (fun i => Bundle.prod (q16 (q25.run (q43.run
          (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1
          ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q26 (q43.run (q45.run (q55.run
          (q61.run i))))⟩)))) q140 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q46 (q55.run (q61.run i))) q154 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q46 q47 q55) q61) :);
          have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@scene._proof_1 z q71 y v) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ q71.val _ (fun i => Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run
          (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) q72 q70 :); have q158 := (@Transfer.Prog.models_push q61.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes v q71) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q33 v) q71.val) q71.val) (scene y v) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q46 (q55.run
          (q61.run i))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩) (fun i => Kiln.glass (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2 (q5.run
          (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i))))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q26 (q43.run (q45.run (q55.run (q61.run i))))⟩)))) (q46 (q55.run (q61.run i))) 0) q157 q156 :);
          have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z a b) _ q135 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i)))))))) q140 q67 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) q162 q134 :);
          have q164 := (@Transfer.Prog.models_push q61.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z q71 a) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 q71.val) a.val) b.val) (fst a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, Shape.prod (q6 (q9.run
          (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, q10 (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig) q163 q161 :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 z q71 a b f (fst a b)) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q62 q163 q63) q161) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q25.run (q43.run
          (q45.run (q55.run (q61.run i))))))) q140 q134 :); have q169 := (@Transfer.Prog.models_push q61.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q167 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 q71.val) b.val) q159 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, q10 (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩) (fun i => q62 i ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run
          (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig) q168 q166 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ q135 :);
          have q171 := (@Transfer.Prog.models_push q61.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q167 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q167 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 q71.val) b.val) q159) (snd a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, Shape.prod (q6 (q9.run (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q62 i ∘ₗ LinearMap.fst (Grid.𝕜 (q2
          (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10
          (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig) q169 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q167 _ (q159 - snd a b) _ (fun i => q62 i ∘ₗ LinearMap.fst (Grid.𝕜
          (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig) q164 (Transfer.Prog.rep_read _ _ _ _ _ q165 _ q171) :); have q173 := (@Transfer.Prog.models_push q61.stage
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z q71 q71) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes v q71) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q33 v) q71.val) q71.val) (scene y v)) g (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q46 (q55.run
          (q61.run i))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))⟩, Kiln.glass (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))⟩, q26 (q43.run (q45.run (q55.run (q61.run i))))⟩)))) (q46 (q55.run (q61.run i))) 0⟩) (fun i => LinearMap.prod (LinearMap.fst (Grid.𝕜 (q2
          (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))).Sig) (q62 i ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10
          (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig)) q158 (Transfer.Prog.rep_read _ _ _ _ _ q160 _ q172) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Scene.map._proof_1 z q71 q71 v (scene y v) g) _ q173 :); have q175 := (@Transfer.Prog.models_push q61.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2 ρ.1.2 ρ.2) (fun ρ =>
          Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes v q71) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes v q71) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q33 v) q71.val) (scene (chart x f) v)) (Scene.map (scene y v) g) (fun
          (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (Frame.toPalette ρ.2).K.V) × Shape (Frame.toPalette ρ.1.2).g) => Mold ρ.1.1.2 ρ.1.2 ρ.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (Frame.toPalette ρ.2).K.V) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Option (Frame.toPalette ρ.2).K.V) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q46 (q55.run (q61.run i)))) (Shape.prod (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (Kiln.glass (Bundle.turn (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run
          (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1 (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape
          (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56
          (q61.run i)⟩ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                             (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) (q62 i)).1.1.1.1.1.2) (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56
          (q61.run i)⟩ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                             (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) (q62 i)).1.1.1.2, (Sigma.mk (β := fun
          (ρ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol
                   (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M }) => Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) => Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C) ρ.1.2) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) => Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (Frame.toPalette ρ.2).g) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Frame) PUnit.unit (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))))) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i)))))))) (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))), q56
          (q61.run i)⟩ : { ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Bundle (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                             (Frame.toPalette ρ.1.1.2).C) ρ.1.2 // Shape.vol (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.2 ≤ Nat.cast (Frame.toPalette ρ.1.1.1.2).s.M })
          (q62 i)).1.2⟩ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g // Shape.vol (g := (Frame.toPalette ρ.1.2).g) ρ.2 ≤ Nat.cast (Frame.toPalette ρ.1.2).s.M }))))) (reflect (q62 i))) (q46 (q55.run (q61.run i)))
          (OfNat.ofNat (nat_lit 0)))) (fun i => Mold.map (Kiln.glass (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run i)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))⟩, q10 (q15.run (q25.run
          (q43.run (q45.run (q55.run (q61.run i))))))⟩, q26 (q43.run (q45.run (q55.run (q61.run i))))⟩)))) (q46 (q55.run (q61.run i))) 0) (LinearMap.prod (LinearMap.fst (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run
          (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig) (q62 i ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run
          (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
          (q61.run i))))))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run i)))))))).Sig (q10 (q15.run
          (q25.run (q43.run (q45.run (q55.run (q61.run i))))))).Sig))) q144 q174 :); have q176 := (Transfer.Prog.tr_readProp _ (fun ρ => Mold.Same ρ.1.2 ρ.2) _ _ q175 :);
          have q180 : (∀ (q177 : ShelfModel.Sample), let s := Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run
            (q61.run q177))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))⟩, q10
            (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))⟩, q26 (q43.run (q45.run (q55.run (q61.run q177))))⟩))); Mold.Same (Kiln.glass (Bundle.turn (Bundle.prod (q16 (q25.run (q43.run (q45.run (q55.run
            (q61.run q177)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))) (chart._proof_1
            ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))⟩, q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run
            (q55.run (q61.run q177))))))⟩, q16 (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))⟩, q56 (q61.run q177)⟩, q62 q177⟩)))) (reflect (q62 q177))) (q46 (q55.run (q61.run q177))) 0) (Mold.map (Kiln.glass (Bundle.prod (q16
            (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))) (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))) (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
            (q61.run q177))))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))⟩, q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))⟩, q26 (q43.run
            (q45.run (q55.run (q61.run q177))))⟩)))) (q46 (q55.run (q61.run q177))) 0) (LinearMap.prod (LinearMap.fst (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))).g) (q6 (q9.run (q15.run
            (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))).Sig) (q62 q177 ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q9.run (q15.run (q25.run (q43.run (q45.run
            (q55.run (q61.run q177))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))).Sig - LinearMap.snd (Grid.𝕜 (q2 (q5.run
            (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177))))))))).g) (q6 (q9.run (q15.run (q25.run (q43.run (q45.run (q55.run (q61.run q177)))))))).Sig (q10 (q15.run (q25.run (q43.run (q45.run (q55.run
            (q61.run q177))))))).Sig)))) := (fun (q177 : ShelfModel.Sample) => let q178 := (q25.run (q43.run (q45.run (q55.run (q61.run q177)))) :); (q0 _ (q6 (q9.run (q15.run q178))) _ (q16 q178) (q26 (q43.run (q45.run (q55.run
          (q61.run q177))))) (q46 (q55.run (q61.run q177))) (q56 (q61.run q177)) (q62 q177) :) :); have q181 := (Transfer.finish (Scene.Same (scene (chart x f) v) (Scene.map (scene y v) g)) _ q176 q180 :);
          (Transfer.doneBase q61.stage _ q181 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q60 q182 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (_root_.id (@Stamp.pad._proof_2 z b))) _ q54 q184 :) :); (Transfer.discharge _ _
          (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ q33 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q27 q43))) q186 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ y y _ _ q42 q42) q188 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z b)) _ q24 q190 :) :); (Transfer.discharge _ _ (batches a) _ _ q14 q192 :) :); (Transfer.discharge _ _ q8 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q193 :) :); (Transfer.discharge _ _ q8 _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q197 :)
        exact Transfer.doneClose _ _ q199); clear x f v pane_chart h g y hy; intro capture capture capture x capture v capture f s)
    refine ⟨Bundle.turnView _ _,fun _ => rfl, by simp [Kiln.glass,Mold.map]; exact .refl _,?_⟩
    exact fun u => funext fun j => ((reflect f).apply_symm_apply _).symm
  · unfold y; rw [pane_pair ω v h (pad_ready b), pane_pad]
    exact shear_zero ..

theorem sale_chart (h : x.Ready) :
    (x.chart f).sale ω (h.chart f) = (x.sale ω h).image ((Knobs.id _).pair f) :=
  pane_chart ..

/-- Split graph for kernel. -/
def sortK := (x.chart f).low

/-- Split graph for image. -/
def sortI := (x.chart f).high

theorem legal_sortK : Legal (@sortK z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                               Pick.k ρ.1.1.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2))
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val
  (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_chart J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
  (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))
theorem legal_sortI : Legal (@sortI z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2)) (fun ρ => Coin ρ.1.1.1.2 ρ.1.2) (fun ρ =>
                                               Pick.i ρ.1.1.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) (Shape.prod ρ.1.2 ρ.2))
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val
  (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_chart J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
  (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))

@[simp] theorem depth_sortI : (x.sortI f).depth = x.depth + 1 := by simp [sortI]
@[simp] theorem depth_sortK : (x.sortK f).depth = x.depth + 1 := by simp [sortK]

theorem Ready.sortI {x : Batch a} (h : x.Ready) (f : z.sig.Arr a b) :
    (x.sortI f).Ready := (h.chart f).high

theorem Ready.sortK {x : Batch a} (h : x.Ready) (f : z.sig.Arr a b) :
    (x.sortK f).Ready := (h.chart f).low

theorem sale_sortI (h : x.Ready) :
    (x.sortI f).batch.sale ω (h.sortI f) = (x.sale ω h).image f := by
  unfold sortI
  rw [high_eq ω (h.chart f), x.sale_chart f ω h, ← Zone.image_comp]
  congr 1
  (suffices q0 : ∀ (capture : Frame), ∀ (x9 : Shape capture.g), ∀ (x10 : Shape capture.g), ∀ (x11 : Shape.Hom x9 x10), @Eq (Shape.Hom x9 x10) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) (Grid.𝕜 capture.g) x9.Sig
     ((Shape.prod x9 x10).Sig) x10.Sig _ _ _ _ ((Shape.prod x9 x10).add.toAddCommMonoid) _ x9.mod ((Shape.prod x9 x10).mod) x10.mod (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g))
     (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, Shape.prod x9 x10⟩, x10⟩, LinearMap.snd (Grid.𝕜 capture.g) x9.Sig x10.Sig⟩, LinearMap.prod LinearMap.id x11⟩) (LinearMap.snd (Grid.𝕜 capture.g) x9.Sig x10.Sig)
     (LinearMap.prod LinearMap.id x11)) x11 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      have q18 := @Input.knobs._proof_3 z a (prod a b) b (snd a b) (Arr.pair (Knobs.id a) f)
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q44 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q42 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q13 :); have q40 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : Rep q15.stage f q16) => have q19 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q19 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
        (q15.run i)) q20 (Rep.reidx q10 q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run (q15.run i))) q19 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run
        (q15.run i))) (q9 (q15.run i))) q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run i)) q24 (Rep.reidx q10 q15) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.knobs._proof_7 z a b) _ (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _ q23 (Rep.reidx q10 q15)) :); have q27 := (@Transfer.Prog.models_push q15.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (prod a b) b) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (prod a b).val) b.val) (snd a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
        (q15.run i)))⟩, q5 (q8.run (q15.run i))⟩, Shape.prod (q5 (q8.run (q15.run i))) (q9 (q15.run i))⟩, q9 (q15.run i)⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q15.run i)))).g) (q5 (q8.run (q15.run i))).Sig (q9
        (q15.run i)).Sig) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q15.run i))) q23 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q15) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ b.val _ (fun i => q9 (q15.run i)) q28 (Rep.reidx q10 q15) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q23 :);
        have q31 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z a a) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) a.val) b.val) (Knobs.id a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
        (q15.run i)))⟩, q5 (q8.run (q15.run i))⟩, q5 (q8.run (q15.run i))⟩, q9 (q15.run i)⟩) (fun i => LinearMap.id) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2)
        (Input.Map z a b) _ f _ q16 q31 q17 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_5 z a b a (Knobs.id a) f) _ q32 :); have q34 := (@Transfer.Prog.models_push q15.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a (prod a b)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (prod a b) b) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (prod a b).val) b.val) (snd a b)) (Arr.pair (Knobs.id a) f) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run i)))⟩, q5 (q8.run (q15.run i))⟩, Shape.prod (q5 (q8.run (q15.run i))) (q9 (q15.run i))⟩, q9 (q15.run i)⟩, LinearMap.snd (Grid.𝕜 (q2 (q4.run (q8.run (q15.run i)))).g) (q5 (q8.run
        (q15.run i))).Sig (q9 (q15.run i)).Sig⟩) (fun i => LinearMap.prod LinearMap.id (q16 i)) q27 q33 :); have q35 := (Transfer.tr_eq _ _ (Arr.comp (snd a b) (Arr.pair (Knobs.id a) f)) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q34) q17 :); have q38 := (fun (q36 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run (q15.run q36)))) (q5 (q8.run (q15.run q36))) (q9 (q15.run q36)) (q16 q36) :); (Transfer.doneBase q15.stage _
        (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q14 q40 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q42 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q46 :)
      exact Transfer.doneClose _ _ q48); clear f sale_sortI; intro capture capture capture f); rfl

theorem sale_sortK (h : x.Ready) :
    (x.sortK f).batch.sale ω (h.sortK f) = (x.sale ω h).ker f := by
  rw [← ker_proj, ← x.sale_chart f ω h, ← low_eq, ← Zone.image_comp]
  rw [show (fst a b).comp (inl a b) = Knobs.id _ from by (suffices q0 : ∀ (capture : Frame), ∀ (x9 : Shape capture.g), ∀ (x10 : Shape capture.g), @Eq (Shape.Hom x9 x9) (@LinearMap.comp (Grid.𝕜 capture.g) (Grid.𝕜 capture.g)
                                                            (Grid.𝕜 capture.g) x9.Sig ((Shape.prod x9 x10).Sig) x9.Sig _ _ _ _ ((Shape.prod x9 x10).add.toAddCommMonoid) _ x9.mod ((Shape.prod x9 x10).mod) x9.mod (RingHom.id
                                                            (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (RingHom.id (Grid.𝕜 capture.g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x9⟩, Shape.prod x9 x10⟩, x9⟩, LinearMap.fst
                                                            (Grid.𝕜 capture.g) x9.Sig x10.Sig⟩, LinearMap.inl (Grid.𝕜 capture.g) x9.Sig x10.Sig⟩) (LinearMap.fst (Grid.𝕜 capture.g) x9.Sig x10.Sig) (LinearMap.inl
                                                            (Grid.𝕜 capture.g) x9.Sig x10.Sig)) LinearMap.id from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q10 := @Input.knobs._proof_3 z a (prod a b) a (fst a b) (inl a b)
                                                             have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q31 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q29 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run
                                                               (q7.run i))).g) (q9 : Rep q7.stage b.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i)))
                                                               (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i =>
                                                               q5 (q7.run i)) q11 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q11
                                                               (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ b.val _ q8 q13 q9 :);
                                                               have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
                                                               (Input.shapes z) _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q7.run i)) (q8 i)) q12 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g)
                                                               (Input.shapes z) _ a.val _ (fun i => q5 (q7.run i)) q16 (@Rep.reidx _ _ _ a.val q5 q6 q7) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
                                                               (Input.shapes z) _ b.val _ q8 q12 q9 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z a b) _ q18 :); have q20 := (@Transfer.Prog.models_push q7.stage
                                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (prod a b) a) (Transfer.Prog.push
                                                               ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
                                                               (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                               (fixed Frame) Transfer.Prog.empty z.f) a.val) (prod a b).val) a.val) (fst a b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, Shape.prod (q5 (q7.run i))
                                                               (q8 i)⟩, q5 (q7.run i)⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2 (q4.run (q7.run i))).g) (q5 (q7.run i)).Sig (q8 i).Sig) q17 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (Input.knobs._proof_8 z a b) _ q18 :); have q22 := (@Transfer.Prog.models_push q7.stage
                                                               ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a
                                                               (prod a b)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z
                                                               (prod a b) a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) (Transfer.Prog.push
                                                               ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (prod a b).val) a.val) (fst a b)) (inl a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
                                                               (q7.run i))⟩, q5 (q7.run i)⟩, Shape.prod (q5 (q7.run i)) (q8 i)⟩, q5 (q7.run i)⟩, LinearMap.fst (Grid.𝕜 (q2 (q4.run (q7.run i))).g) (q5 (q7.run i)).Sig (q8 i).Sig⟩) (fun i =>
                                                               LinearMap.inl (Grid.𝕜 (q2 (q4.run (q7.run i))).g) (q5 (q7.run i)).Sig (q8 i).Sig) q20 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q12 :);
                                                               have q24 := (Transfer.tr_eq _ _ (Arr.comp (fst a b) (inl a b)) (Knobs.id a) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q22) q23 :); have q27 := (fun
                                                               (q25 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q25))) (q5 (q7.run q25)) (q8 q25) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q24 q27) :) :);
                                                               (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                               (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q29 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                               (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q33 :)
                                                             exact Transfer.doneClose _ _ q35); intro capture capture capture); rfl,Zone.image_id]
  rfl

theorem zone_sortI (h : x.Ready) :
    (x.sortI f).batch.zone (h.sortI f) = (x.zone h).image f := sale_sortI ..

theorem zone_sortK (h : x.Ready) :
    (x.sortK f).batch.zone (h.sortK f) = (x.zone h).ker f := sale_sortK ..

/-- Compress. -/
def press := x.sortI (Knobs.id _)

@[simp] theorem depth_press : x.press.depth = x.depth + 1 := depth_sortI ..

theorem Ready.press {x : Batch a} (h : x.Ready) : x.press.Ready := h.sortI _

theorem sale_press (h : x.Ready) : x.press.batch.sale ω h.press = x.sale ω h :=
  (sale_sortI ..).trans (Zone.image_id ..)

theorem zone_press (h : x.Ready) : x.press.batch.zone h.press = x.zone h :=
  sale_press ..
