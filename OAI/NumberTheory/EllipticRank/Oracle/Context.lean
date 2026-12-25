-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.AutoInt
public import OAI.NumberTheory.RankCircuits.NSA.Sections

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

/-!
# Extending contexts

For work on arbitrary internal types, e.g. rich families
in Low Path. Adapts the legality library (`ISigma`, `ISections`).
-/

universe u v w

/-- Internal dependent family (including its type family), without explicit packing. -/
def Boxed {I : Obj} {D : I → Obj} (x : ∀ i, D i) :=
  IsInternal (fun i => ibox (x i))

variable {I : Obj.{u}} {D : I → Obj.{v}}

theorem IsInternal.opack_apply {J : Obj} {f : I → J} (h : IsInternal f) (i : I) :
    opack f i = f i := ipack_apply_of_internal h i

def IsInternal.sec (h : IsInternal D) (x : ISections D) (i : I) : D i :=
  itransport _ _ (h.opack_apply i) (deval (B := opack D) x i)

theorem IsInternal.sec_ext (h : IsInternal D) {x y : ISections D}
    (e : ∀ i, h.sec x i = h.sec y i) : x = y := by
  refine darr_ext (B := opack D) fun i => ibox_inj ?_
  simpa [sec] using congrArg ibox (e i)

variable {x : ∀ i, D i}

set_option maxHeartbeats 4000000 in
theorem Boxed.family (hx : Boxed x) : IsInternal D := by
  have k : IsInternal (fun i => Dyn.type (ibox (x i))) :=
    IsInternal.comp (by (set_option backward.isDefEq.respectTransparency false in
                         have q1 : (Transfer.Prog.Models ShelfModel.Stage.first Transfer.Prog.empty fun x => ()) := @Transfer.Prog.models_empty ShelfModel.Stage.first
                         have q2 : (Rep ShelfModel.Stage.first (std GermKit.D) fun x => GermKit.D) := @Transfer.tr_std ShelfModel.Stage.first (Type (v + 1)) GermKit.D
                         have q3 : (Transfer.Prog.Models ShelfModel.Stage.first (Transfer.Prog.push Unit (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) Transfer.Prog.empty Dyn) fun i =>
                           ⟨(), GermKit.D⟩) := Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q1 q2
                         have q4 : (Rep ShelfModel.Stage.first (std (Type v)) fun x => Type v) := @Transfer.tr_std ShelfModel.Stage.first (Type (v + 1)) (Type v)
                         have q5 : (Transfer.Prog.Models ShelfModel.Stage.first (Transfer.Prog.push ((_ : Unit) × Type (v + 1)) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push Unit (fun ρ => Type (v + 1))
                           (GermKit.U.standard (Type (v + 1))) Transfer.Prog.empty Dyn) (GermKit.U.standard (Type v))) fun i => ⟨⟨(), GermKit.D⟩, Type v⟩) := Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                           (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q3 q4
                         have q6 : (Rep ShelfModel.Stage.first (α := fun (i : ShelfModel.Sample) => Type (v + 1)) (Transfer.Prog.readType ((_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) (fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type
                           (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))) (Transfer.Prog.push
                           ((_ : Unit) × Type (v + 1)) (fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push Unit (fun (ρ : Unit) => Type (v + 1)) (GermKit.U.standard (Type
                           (v + 1))) Transfer.Prog.empty Dyn) (GermKit.U.standard (Type v)))) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (ρ : Unit) => Type (v + 1)) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type
                           (v + 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type (v + 1)) () GermKit.D) (Type v))) → Sigma.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type
                           (v + 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type (v + 1)) () GermKit.D) (Type v))) := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
                         have q28 : (∀ (q7 : Obj.El (Arr Dyn (GermKit.U.standard (Type v)))) (q8 : Reidx ShelfModel.Stage.first) (q9 : ShelfModel.Sample → GermKit.D → Type v), Rep q8.stage q7 q9 → Transfer.Tr q8.stage
                           (∀ (x : Obj.El Dyn), Dyn.type x = ieval q7 x) fun i => ∀ (y : GermKit.D), y.type = q9 i y) := fun (q7 : Obj.El (Arr Dyn (GermKit.U.standard (Type v)))) (q8 : Reidx ShelfModel.Stage.first)
                           (q9 : ShelfModel.Sample → GermKit.D → Type v) (q10 : Rep q8.stage q7 q9) => have q11 : (Rep q8.stage (std GermKit.D) fun x => GermKit.D) := (@Transfer.tr_std q8.stage (Type (v + 1)) GermKit.D :);
                           have q26 : (∀ (q12 : Obj.El Dyn) (q13 : Reidx q8.stage) (q14 : ShelfModel.Sample → GermKit.D.{v}), Rep q13.stage (α := fun (i : ShelfModel.Sample) => GermKit.D) q12 q14 → Transfer.Tr q13.stage
                             (Dyn.type q12 = ieval q7 q12) fun (i : ShelfModel.Sample) => GermKit.D.type (Sigma.snd (β := fun (ρ : Unit) => GermKit.D) (Sigma.mk (β := fun (ρ : Unit) => GermKit.D) () (q14 i))) = (Sigma.mk (β := fun
                             (ρ : (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type
                             (v + 1)) => Type (v + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type
                             (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))).fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1))) (Sigma.mk (β := fun
                             (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type
                             (v + 1)) => Type (v + 1))) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type (v + 1)) () GermKit.D) (Type v)) (q9 (q13.run i)))
                             (q14 i) : (ρ : (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun
                             (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))).fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1))).1.2
                             (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun
                             (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))).fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1))) (Sigma.mk
                             (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun
                             (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type (v + 1)) () GermKit.D) (Type v)) (q9 (q13.run i)))
                             (q14 i)).2) := (fun (q12 : Obj.El Dyn) (q13 : Reidx q8.stage) (q14 : ShelfModel.Sample → GermKit.D) (q15 : Rep q13.stage q12 q14) =>
                           have q16 : (Transfer.Prog.Models q13.stage (Transfer.Prog.push Unit (fun ρ => GermKit.D) Dyn Transfer.Prog.empty q12) fun i => ⟨(), q14 i⟩) := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ q12 _ q14
                           (@Transfer.Prog.models_empty q13.stage) q15 :); have q17 : (Rep q13.stage (α := fun (i : ShelfModel.Sample) => Type v) (Transfer.Prog.readType ((_ : Unit) × GermKit.D) (fun (ρ : (_ : Unit) × GermKit.D) => ρ.snd
                                                                             (β := fun (ρ : Unit) => GermKit.D).type) (Transfer.Prog.push Unit (fun (ρ : Unit) => GermKit.D) Dyn Transfer.Prog.empty q12)) fun (i : ShelfModel.Sample) =>
                                                                             GermKit.D.type (Sigma.snd (β := fun (ρ : Unit) => GermKit.D) (Sigma.mk (β := fun (ρ : Unit) => GermKit.D) () (q14 i)))) := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.2.type) _ _ q16 :); have q18 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type (v + 1)) × Type (v + 1)) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push
                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type (v + 1)) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Dyn (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (v + 1)) × Type (v + 1)) (fun ρ =>
                                                   ρ.1.2 → ρ.2) (Arr Dyn (GermKit.U.standard (Type v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (v + 1)) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1)))
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) Transfer.Prog.empty Dyn) (GermKit.U.standard (Type v))) q7) q12) (GermKit.U.standard
                                                   (Type v))) := (@ieval._proof_1 Dyn (GermKit.U.standard (Type v)) q7 q12 :); have q19 : (Rep q13.stage (std GermKit.D) fun x => GermKit.D) := (@Transfer.tr_std q13.stage (Type
                           (v + 1)) GermKit.D :); have q20 : (Transfer.Prog.Models q13.stage (Transfer.Prog.push Unit (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) Transfer.Prog.empty Dyn) fun i =>
                                                    ⟨(), GermKit.D⟩) := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) (@Transfer.Prog.models_empty q13.stage) q19 :);
                           have q21 : (Rep q13.stage (std (Type v)) fun x => Type v) := (@Transfer.tr_std q13.stage (Type (v + 1)) (Type v) :);
                           have q22 : (Transfer.Prog.Models q13.stage (Transfer.Prog.push ((_ : Unit) × Type (v + 1)) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push Unit (fun ρ => Type (v + 1))
                             (GermKit.U.standard (Type (v + 1))) Transfer.Prog.empty Dyn) (GermKit.U.standard (Type v))) fun i => ⟨⟨(), GermKit.D⟩, Type v⟩) := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                           (v + 1))) _ (GermKit.U.standard (Type v)) _ (fun i => Type v) q20 q21 :); have q23 : (Transfer.Prog.Models q13.stage (Transfer.Prog.push ((_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) (fun ρ =>
                                                                                                       ρ.fst.snd → ρ.snd) (Arr Dyn (GermKit.U.standard (Type v))) (Transfer.Prog.push ((_ : Unit) × Type (v + 1)) (fun ρ => Type (v + 1))
                                                                                                       (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push Unit (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                                                       (v + 1))) Transfer.Prog.empty Dyn) (GermKit.U.standard (Type v))) q7) fun i => ⟨⟨⟨(), GermKit.D⟩, Type v⟩, q9
                                                                                                       (q13.run i)⟩) := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Dyn (GermKit.U.standard (Type v))) _ q7 _ (fun i => q9
                           (q13.run i)) q22 (Rep.reidx q10 q13) :); have q24 : (Transfer.Prog.Models q13.stage (Transfer.Prog.push ((ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) × (ρ.fst.snd → ρ.snd)) (fun ρ => ρ.fst.fst.snd) Dyn
                                                                      (Transfer.Prog.push ((_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) (fun ρ => ρ.fst.snd → ρ.snd) (Arr Dyn (GermKit.U.standard (Type v))) (Transfer.Prog.push
                                                                      ((_ : Unit) × Type (v + 1)) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push Unit (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                      (v + 1))) Transfer.Prog.empty Dyn) (GermKit.U.standard (Type v))) q7) q12) fun i => ⟨⟨⟨⟨(), GermKit.D⟩, Type v⟩, q9 (q13.run i)⟩, q14 i⟩) := (Transfer.Prog.models_push _
                           (fun ρ => ρ.1.1.2) Dyn _ q12 _ q14 q23 q15 :); have q25 : (Transfer.Tr q13.stage (Dyn.type q12 = ieval q7 q12) fun (i : ShelfModel.Sample) => GermKit.D.type (Sigma.snd (β := fun (ρ : Unit) => GermKit.D) (Sigma.mk
                                                                            (β := fun (ρ : Unit) => GermKit.D) () (q14 i))) = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) × (ρ.fst (β := fun
                                                                            (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)))) =>
                                                                            ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) =>
                                                                            Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))).fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun
                                                                            (ρ : Unit) => Type (v + 1))) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type
                                                                            (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type
                                                                            (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type (v + 1)) () GermKit.D) (Type v)) (q9 (q13.run i))) (q14 i) : (ρ : (ρ : (_ : (_ : Unit) × Type
                                                                            (v + 1)) × Type (v + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun
                                                                            (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type
                                                                            (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))).fst (β := fun
                                                                            (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1))).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type
                                                                            (v + 1)) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type
                                                                            (v + 1)) => Type (v + 1)))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type
                                                                            (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1))).fst (β := fun (ρ : (_ : Unit) × Type
                                                                            (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1))) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type (v + 1)) × Type (v + 1)) => ρ.fst (β := fun
                                                                            (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)).snd (β := fun (ρ : Unit) => Type (v + 1)) → ρ.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)))
                                                                            (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type (v + 1)) () GermKit.D) (Type v)) (q9 (q13.run i)))
                                                                            (q14 i)).2) := (Transfer.tr_eq _ _ (Dyn.type q12) (ieval q7 q12) _ _ q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q24) :); (q25 :) :);
                           have q27 : (Transfer.Tr q8.stage (∀ (x : Obj.El Dyn), Dyn.type x = ieval q7 x) fun i => ∀ (y : GermKit.D), y.type = q9 i y) := (Transfer.tr_all _ _ (fun i => Dyn.type i = ieval q7 i) (fun i i_1 =>
                           i_1.type = q9 i i_1) q11 q26 :); (q27 :)
                         have q29 : (Transfer.Tr ShelfModel.Stage.first (∃ (x : Obj.El (Arr Dyn (GermKit.U.standard (Type v)))), ∀ (i : Obj.El Dyn), Dyn.type i = ieval x i) fun (i : ShelfModel.Sample) => ∃ (y : Sigma.snd (β := fun
                           (ρ : Unit) => Type (v + 1)) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type
                           (v + 1)) () GermKit.D) (Type v))) → Sigma.snd (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type (v + 1)) => Type (v + 1)) (Sigma.mk (β := fun (ρ : Unit) => Type
                           (v + 1)) () GermKit.D) (Type v))), ∀ (i : GermKit.D.{v}), i.type = y i) := Transfer.tr_ex (Arr Dyn (GermKit.U.standard (Type v))) _ (fun g => ∀ (i : Obj.El Dyn), Dyn.type i = ieval g i) (fun i g =>
                           ∀ (i : GermKit.D), i.type = g i) q6 q28
                         have q31 : (∀ (q30 : ShelfModel.Sample), ∃ (g : GermKit.D → Type v), ∀ (i : GermKit.D), i.type = g i) := fun (q30 : ShelfModel.Sample) => @AutoInt.solve GermKit.D (Type v) GermKit.D.type
                         exact AutoInt.of_spec (Transfer.finish _ _ q29 q31))) hx
  simpa using k

def Boxed.code (hx : Boxed x) : ISections D :=
  Dyn.unpack (opack D) (opack fun i => ibox (x i)) fun i => by
    rw [IsInternal.opack_apply hx, hx.family.opack_apply, Dyn.type_ibox]

@[simp] theorem IsInternal.sec_code (h : IsInternal D) (hx : Boxed x) (i : I) :
    h.sec hx.code i = x i := by
  apply ibox_inj
  unfold sec Boxed.code
  rw [ibox_itransport, Dyn.unpack_apply, IsInternal.opack_apply hx]

theorem Boxed.sections (hx : Boxed x) :
    ∃ y : ISections D, ∃ h : IsInternal D, x = h.sec y :=
  ⟨hx.code, hx.family, funext fun _ => (IsInternal.sec_code ..).symm⟩

theorem IsInternal.boxed {J : Obj} {f : I → J} (h : IsInternal f) : Boxed f := by
  obtain ⟨_,rfl⟩ := h
  unfold Boxed
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
     (@Transfer.Prog.models_empty q1) q3 :); have q47 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ q4 q6 q5 :);
     have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q46 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage qi1 q10) =>
     have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (@Transfer.tr_std q9.stage (Type
     (u_1 + 1)) GermKit.D :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ Dyn _ (fun i => GermKit.D) q12 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
     ρ.1.2 → ρ.2) _ _ q14 :); have q40 := (fun (q16 : Obj.El.{max u (u_1 + 1)} (Arr.{u, u_1 + 1} I Dyn.{u_1})) (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q9 (@Reidx.run
     (@Reidx.stage q1 q9) q17 i)) → GermKit.D.{u_1}) (q19 : Rep q17.stage q16 q18) => have q38 := (fun (q20 : Obj.El I) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q9.run (q17.run (q21.run i))))
     (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q9.run (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
     (Rep.reidx (Rep.reidx q5 q9) q17) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q9.run (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
     (Rep.reidx (Rep.reidx q3 q9) q17) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q9.run (q17.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
     (Rep.reidx q5 q9) q17) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ qi1 _ (fun i => q10 (q17.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q11 q17) q21) :); have q28 := (Transfer.Prog.models_push _
     (fun ρ => ρ.1.1.2) I _ q20 _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J qi1 q20) _ q28 :); have q30 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) J
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) (ieval qi1 q20) (fun i => ⟨PUnit.unit, q4 (q9.run (q17.run (q21.run i)))⟩) (fun i => q10 (q17.run (q21.run i))
     (q22 i)) q24 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 J (ieval qi1 q20)) _ q30 :); have q32 := (@Transfer.tr_std q21.stage (Type (u_1 + 1)) GermKit.D :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
     Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ Dyn _ (fun i => GermKit.D) q25 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{u, u_1 + 1} I Dyn.{u_1}) _ q16 _ (fun i => q18 (q21.run i)) q33
     (Rep.reidx q19 q21) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q20 _ q22 q34 q23 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Dyn q16 q20) _ q35 :); (Transfer.tr_eq _ _ (ibox
     (ieval qi1 q20)) (ieval q16 q20) _ _ q31 q36 :) :); (Transfer.tr_all _ _ (fun i => ibox (ieval qi1 i) = ieval q16 i) (fun i i_1 => { type := q4 (q9.run (q17.run i)), val := q10 (q17.run i) i_1 } = q18 i i_1) (Rep.reidx
     (Rep.reidx q3 q9) q17) q38 :) :); have q41 := (@Transfer.tr_ex q9.stage (Arr.{u, u_1 + 1} I Dyn.{u_1}) (fun (i : ShelfModel.Sample) => q2 (@Reidx.run q1 q9 i) → GermKit.D.{u_1}) (fun g => ∀ (i : Obj.El I), ibox
     (ieval qi1 i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), { type := q4 (q9.run i), val := q10 i i_1 } = g i_1) q15 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q42)) GermKit.D (fun i =>
     { type := q4 (q9.run q42), val := q10 q42 i }) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Arr I J) _ _ q8 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type
     (u_1 + 1)) (Type u_1)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q49 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q51))

theorem Boxed.internal {J : Obj} {f : I → J} (h : Boxed f) : IsInternal f := by
  obtain ⟨_,_,rfl⟩ := h.sections
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q6 := GermKit.U.standard (Type u_1)
   have q8 := fun (q7 : Obj.El I) => id (IsInternal.opack_apply qi2 q7)
   let q13 := opack fun (i : Obj.El I) => J
   have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q99 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) => have q27 := (fun (q9 : Obj.El I)
     (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i)) (q12 : Rep q10.stage q9 q11) => have q14 := (@Transfer.tr_std q10.stage (Type (u_1 + 1)) (Type u_1) :); have q19 := (fun (q15 : Obj.El I) (q16 : Reidx q10.stage)
     (q17 : (i : ShelfModel.Sample) → q2 (q10.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => Rep.reidx (Rep.reidx q5 q10) q16 :); have q20 := (opack_rep _ _ (fun i => J) _ _ (fun i i_1 => q4 (q10.run i)) (Rep.reidx q3 q10) q14 q19 :);
     have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
     Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q6 _ (fun i => Type u_1) q21 q14 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q6) _ q13 _ (fun i i_1 => q4 (q10.run i)) q22 q20 :);
     have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q9 _ q11 q23 q12 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 q13 q9) _ q24 :); (Transfer.tr_eq _ _ (ieval q13 q9) _ _ _ q25
     (Rep.reidx q5 q10) :) :); have q28 := (Transfer.tr_all _ _ (fun i => ieval q13 i = J) (fun i i_1 => q4 i = q4 i) q3 q27 :); have q98 := (fun (q29 : Reidx q1) (q30 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q29.run i)), q4 (q29.run i) = q4
     (q29.run i)) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q3 q29) :);
     have q32 := (@Transfer.tr_std q29.stage (Type (u_1 + 1)) (Type u_1) :); have q37 := (fun (q33 : Obj.El I) (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → q2 (q29.run (q34.run i))) (q36 : Rep q34.stage q33 q35) => Rep.reidx
     (Rep.reidx q5 q29) q34 :); have q38 := (opack_rep _ _ (fun i => J) _ _ (fun i i_1 => q4 (q29.run i)) (Rep.reidx q3 q29) q32 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_1) (Arr I (fixed (Type u_1))) _ (opack
     fun i => J) _ (fun i i_1 => q4 (q29.run i)) q31 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q39 :); have q96 := (fun (q41 : Reidx q29.stage) (q42 : (i : ShelfModel.Sample) → q2 (q29.run
     (q41.run i)) → q4 (q29.run (q41.run i))) (q43 : Rep q41.stage qi1 q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q29.run (q41.run i)))
     (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q3 q29) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q6 _ J _ (fun i => q4 (q29.run (q41.run i))) q44 (Rep.reidx (Rep.reidx q5 q29) q41) :);
     have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q90 := (fun (q47 : Obj.El (Arr I J)) (q48 : Reidx q41.stage) (q49 : (i : ShelfModel.Sample) → q2 (q29.run (q41.run (q48.run i))) → q4 (q29.run (q41.run
     (q48.run i)))) (q50 : Rep q48.stage q47 q49) => have q88 := (fun (q51 : Obj.El I) (q52 : Reidx q48.stage) (q53 : (i : ShelfModel.Sample) → q2 (q29.run (q41.run (q48.run (q52.run i))))) (q54 : Rep q52.stage q51 q53) =>
     have q55 := (itransport._proof_2 _ _ (IsInternal.opack_apply qi2 q51) (deval qi1 q51) :); have q57 := (fun (q56 : ShelfModel.Sample) => q30 (q41.run (q48.run (q52.run q56))) (q53 q56) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
     (Rep.reidx q3 q29) q41) q48) q52 :); have q59 := (@Transfer.tr_std q52.stage (Type (u_1 + 1)) (Type u_1) :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q29) q41) q48) q52 :); have q65 := (fun (q60 : Obj.El I)
     (q61 : Reidx q52.stage) (q62 : (i : ShelfModel.Sample) → q2 (q29.run (q41.run (q48.run (q52.run (q61.run i)))))) (q63 : Rep q61.stage q60 q62) => Rep.reidx q64 q61 :); have q66 := (opack_rep _ _ (fun i => J) _ _ (fun i i_1 => q4
     (q29.run (q41.run (q48.run (q52.run i))))) q58 q59 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q29.run (q41.run (q48.run (q52.run i)))))
     (@Transfer.Prog.models_empty q52.stage) q58 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type (u_1 + 1)) (GermKit.U.standard (Type (u_1 + 1))) _ q6 _ (fun i => Type u_1) q67 q59 :); have q69 := (Transfer.Prog.models_push _
     (fun ρ => ρ.1.2 → ρ.2) (Arr I q6) _ q13 _ (fun i i_1 => q4 (q29.run (q41.run (q48.run (q52.run i))))) q68 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q51 _ q53 q69 q54 :);
     have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 q13 q51) _ q70 :); let q72 := (ieval q13 q51 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q6 _ q72 _ (fun i => q4 (q29.run (q41.run (q48.run
     (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q6 _ J _ (fun i => q4 (q29.run (q41.run (q48.run (q52.run i))))) q73 q64 :); let q75 := (Transfer.Prog.push
     ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_1) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q6 Transfer.Prog.empty q72) J :); have q76 := (@Transfer.Prog.models_assumeProof q52.stage
     ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) (fun ρ => ρ.1.2 = ρ.2) (q72 = J) q75 (IsInternal.opack_apply qi2 q51) (fun i => ⟨⟨PUnit.unit, q4 (q29.run (q41.run (q48.run (q52.run i))))⟩, q4 (q29.run (q41.run (q48.run
     (q52.run i))))⟩) q57 q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_1) (Arr I (fixed (Type u_1))) _ (opack fun i => J) _ (fun i i_1 => q4 (q29.run (q41.run (q48.run (q52.run i))))) q67
     (@opack_rep _ I _ _ _ _ _ q58 q59 q65) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr (opack fun (i : Obj.El I) => J)) _ qi1 _ (fun i => q42 (q48.run (q52.run i))) q77 (Rep.reidx
     (@Rep.reidx _ _ _ qi1 q42 q43 q48) q52) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q51 _ q53 q78 q54 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I (opack fun i => J) qi1 q51) _ q79 :);
     have q81 := (IsInternal.opack_apply qi2 q51 :); have q82 := (@Transfer.Prog.models_push q52.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_1 // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q72 (Transfer.Prog.assumeProof
     ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) (fun ρ => ρ.1.2 = ρ.2) (q72 = J) q75 q81) (deval qi1 q51) (fun i => ⟨⟨⟨PUnit.unit, q4 (q29.run (q41.run (q48.run (q52.run i))))⟩, q4 (q29.run (q41.run (q48.run (q52.run i))))⟩, q30 (q41.run
     (q48.run (q52.run i))) (q53 i)⟩) (fun i => q42 (q48.run (q52.run i)) (q53 i)) q76 q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q6 _ J _ (fun i => q4 (q29.run (q41.run (q48.run (q52.run i))))) q67 q64 :);
     have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q47 _ (fun i => q49 (q52.run i)) q83 (Rep.reidx q50 q52) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q51 _ q53 q84 q54 :);
     have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J q47 q51) _ q85 :); (Transfer.tr_eq _ _ (IsInternal.sec qi2 qi1 q51) (ieval q47 q51) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q82) q86 :) :); (Transfer.tr_all _ _
     (fun i => IsInternal.sec qi2 qi1 i = ieval q47 i) (fun i i_1 => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q4 (q29.run (q41.run (q48.run i)))⟩, q4 (q29.run (q41.run (q48.run i)))⟩, q30 (q41.run (q48.run i)) i_1⟩, q42 (q48.run i) i_1⟩)
     (q42 (q48.run i) i_1) = q49 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q41) q48) q88 :) :); have q91 := (@Transfer.tr_ex q41.stage (Arr I J) (fun i => q2 (q29.run (q41.run i)) → q4 (q29.run (q41.run i))) (fun g =>
     ∀ (i : Obj.El I), IsInternal.sec qi2 qi1 i = ieval g i) (fun i g => ∀ (i_1 : q2 (q29.run (q41.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q4 (q29.run (q41.run i))⟩, q4 (q29.run (q41.run i))⟩, q30 (q41.run i) i_1⟩, q42 i i_1⟩)
     (q42 i i_1) = g i_1) q46 q90 :); have q94 := (fun (q92 : ShelfModel.Sample) => @AutoInt.solve (q2 (q29.run (q41.run q92))) (q4 (q29.run (q41.run q92))) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q4 (q29.run (q41.run q92))⟩, q4
     (q29.run (q41.run q92))⟩, q30 (q41.run q92) i⟩, q42 q92 i⟩) (q42 q92 i)) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q91 q94) :) :); (Transfer.discharge _ _ (ISections fun (i : Obj.El I) => J) _ _ q40 q96 :) :);
     (Transfer.dischargeProof _ _ _ q8 _ q28 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q101 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q103))

theorem Boxed.pull (hx : Boxed x) {J : Obj} {u : J → I} (hu : IsInternal u) :
    Boxed (fun j => x (u j)) :=
  IsInternal.comp hx hu

theorem Legal.isBoxed [Testable I] (hx : Legal x) : Boxed x :=
  hx.boxed.internal

theorem Boxed.legal (hx : Boxed x) : Legal x := by
  obtain ⟨_,rfl⟩ := hx.family
  obtain ⟨_,_,rfl⟩ := hx.sections
  rename_i p4_1 p4_2 p4_3
  exact fun (I_1 : Probe) =>
          plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I_1)) (x : Obj.El ↑J → Obj.El I) (a : Plot x) =>
            Transfer.Prog.plot_read
              ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) × ρ.1.1.2)
              (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) × ρ.1.1.2) =>
                ρ.1.1.2)
              (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) × ρ.1.1.2) =>
                cast (itransport._proof_1 ρ) ρ.2)
              (Transfer.Prog.plot_push { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }
                (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) => ρ.1.1.2)
                (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v)
                  (fun (ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v) => ρ.1.2 = ρ.2)
                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type v)
                    (fun (ρ : (_ : PUnit.{1}) × Type v) => Type v)
                    (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type v)
                      (legal_auto Transfer.Prog.empty J)
                      (Plot.app (legal_ieval_const (opack (ieval p4_1)) J) ‹Plot x›))
                    (Plot.app (legal_ieval_const p4_1 J) ‹Plot x›)))
                (Transfer.Prog.plot_read
                  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) ×
                    ρ.1.1.2)
                  (fun
                      (ρ :
                        (ρ :
                          (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) ×
                          ρ.1.1.2) =>
                    ρ.1.1.2 ρ.2)
                  (fun
                      (ρ :
                        (ρ :
                          (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) ×
                          ρ.1.1.2) =>
                    ρ.1.2 ρ.2)
                  (Transfer.Prog.plot_push
                    ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x))
                    (fun
                        (ρ :
                          (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) =>
                      ρ.1.1.2)
                    (legal_auto
                      (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v))
                        (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) => (x : ρ.1.2) → ρ.2 x)
                        (DArr (opack (ieval p4_1)))
                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
                          (fun (ρ : (_ : PUnit.{1}) × Type u) => ρ.2 → Type v) (I ⟶ᵢ fixed (Type v))
                          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u)
                            (GermKit.U.standard (Type u)) Transfer.Prog.empty I)
                          (opack (ieval p4_1)))
                        p4_2)
                      J)
                    ‹Plot x›)))

/-! ## Extending a context -/

/-- Extend the context by an index of family type D. -/
def Extend (D : I → Obj.{v}) : Obj := ISigma (opack D)

def Extend.index (p : Extend D) : I := ISigma.fst (A := opack D) p

namespace IsInternal

open Extend

def slot (h : IsInternal D) (p : Extend D) : D (index p) :=
  itransport _ _ (h.opack_apply (index p)) (ISigma.snd p)

def pair (h : IsInternal D) (i : I) (k : D i) : Extend D :=
  ISigma.mk i (itransport _ _ (h.opack_apply i).symm k)

@[simp] theorem index_pair (h : IsInternal D) (i : I) (k : D i) : index (h.pair i k) = i := by
  obtain ⟨_,rfl⟩ := h
  (suffices q0 : ∀ {I : Type u} (w : I → Type v) (i : I) (capture : w i = (fun (x : I) => w x) i) (k : w i), Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast (itransport._proof_1.{v} (Sigma.mk (β := fun
     (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (w i))
     ((fun (x : I) => w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k)) = i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q5 := GermKit.U.standard (Type v)
      let q11 := Arr I q5
      have q15 := @Exists.intro (Obj.El q11) (fun g => ieval qi1 = ieval g) qi1 rfl
      let q22 := opack (ieval qi1)
      let q39 := ieval qi1 i
      let q40 := ieval q22 i
      let q52 := pair q15 i k
      have q70 := Eq.symm (opack_apply q15 i)
      let q71 := itransport q39 q40 q70 k
      have q102 := fun (q1 : ShelfModel.Stage) => have q100 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q99 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Type v) (q10 : Rep q8.stage qi1 q9) => have q97 := (fun
        (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q17 := (@Transfer.tr_std q12.stage (Type (v + 1)) (Type v) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
        (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q16 q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q12.run i)) q18 (Rep.reidx q10 q12) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q13 q19 q14 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 i) _ q20 :); have q33 := (fun (q23 : Obj.El I) (q24 : Reidx q12.stage)
        (q25 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q12.run
        (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q24) :); have q28 := (@Transfer.tr_std q24.stage (Type (v + 1)) (Type v) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type
        (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q12.run (q24.run i))) q29 (Rep.reidx
        (Rep.reidx q10 q12) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q30 q26 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q23) _ q31 :) :); have q34 := (opack_rep _ _
        (ieval qi1) _ _ (fun i x => q9 (q12.run i) x) (Rep.reidx (Rep.reidx q3 q8) q12) q17 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
        Type v) q16 q17 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) _ q22 _ (fun i x => q9 (q12.run i) x) q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ q13 q36 q14 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q22 i) _ q37 :); have q95 := (fun (q41 : Reidx q12.stage) (q42 : ∀ (i : ShelfModel.Sample), q9 (q12.run (q41.run i))
        (q13 (q41.run i)) = q9 (q12.run (q41.run i)) (q13 (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q12.run (q41.run i))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q41) :); have q44 := (@Transfer.tr_std q41.stage (Type (v + 1)) (Type v) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1))
        (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q12.run (q41.run i))) q45 (Rep.reidx (Rep.reidx q10 q12) q41) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q13 (q41.run i)) q46 (Rep.reidx q14 q41) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 i) _ q47 :); have q94 := (fun
        (q49 : Reidx q41.stage) (q50 : (i : ShelfModel.Sample) → q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))) (q51 : Rep q49.stage k q50) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q41) q49 :);
        have q54 := (@Transfer.tr_std q49.stage (Type (v + 1)) (Type v) :); have q66 := (fun (q55 : Obj.El I) (q56 : Reidx q49.stage) (q57 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q41.run (q49.run (q56.run i))))))
        (q58 : Rep q56.stage q55 q57) => have q59 := (@Transfer.tr_std q56.stage (Type (v + 1)) (Type v) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q12.run
        (q41.run (q49.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ _ _ I _ q53 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i =>
        Type v) q60 q59 :); have q62 := (Rep.reidx (@Rep.reidx _ q11 _ qi1 _ (Rep.reidx (Rep.reidx q10 q12) q41) q49) q56 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q12.run (q41.run
        (q49.run (q56.run i))))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q55 _ q57 q63 q58 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q55) _ q64 :) :); have q67 := (opack_rep _ _
        (ieval qi1) _ _ (fun i x => q9 (q12.run (q41.run (q49.run i))) x) q53 q54 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q12.run (q41.run (q49.run i)))))
        (@Transfer.Prog.models_empty q49.stage) q53 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ q22 _ (fun i x => q9 (q12.run (q41.run (q49.run i))) x) q68 q67 :); have q73 := (fun
        (q72 : ShelfModel.Sample) => q42 (q49.run q72) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q68 q54 :); have q75 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q12) q41) q49 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q12.run (q41.run (q49.run i)))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ (fun i => q13 (q41.run (q49.run i))) q76 (Rep.reidx (Rep.reidx q14 q41) q49) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 i) _ q77 :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => Type v) q5 _ q39 _ (fun i => q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed
        (Type v)) q22 i) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ q22 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q68 q54) q67) (Rep.reidx (Rep.reidx q14 q41) q49)) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q40 _ (fun i => q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))) q79 q80 :); have q82 := (@Transfer.Prog.models_assumeProof q49.stage
        ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q39 = q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q39) q40) q70
        (fun i => ⟨⟨PUnit.unit, q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))⟩, q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))⟩) q73 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q39 _ k _ q50 q82 q51 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q70 k) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q13 (q41.run (q49.run i))) q69
        (Rep.reidx (Rep.reidx q14 q41) q49) :); have q86 := (@Transfer.Prog.models_push q49.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q40 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) q22) i) q71 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q12.run (q41.run (q49.run i))))⟩, fun x => q9 (q12.run (q41.run (q49.run i))) x⟩, q13 (q41.run (q49.run i))⟩) (fun i => cast (itransport._proof_1
        ⟨⟨⟨⟨PUnit.unit, q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))⟩, q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))⟩, q42 (q49.run i)⟩, q50 i⟩) (q50 i)) q85 q84 :);
        have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q22 i q71) _ q86 :); have q88 := (@Transfer.Prog.models_push q49.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) (ISigma q22)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q22) q52 (fun i => ⟨⟨PUnit.unit, q2
        (q8.run (q12.run (q41.run (q49.run i))))⟩, fun x => q9 (q12.run (q41.run (q49.run i))) x⟩) (fun i => ⟨q13 (q41.run (q49.run i)), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run
        (q49.run i)))⟩, q9 (q12.run (q41.run (q49.run i))) (q13 (q41.run (q49.run i)))⟩, q42 (q49.run i)⟩, q50 i⟩) (q50 i)⟩) q69 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q22 q52) _ q88 :);
        have q90 := (Transfer.tr_eq _ _ (index q52) _ _ _ q89 (Rep.reidx (Rep.reidx q14 q41) q49) :); have q92 := (fun (q91 : ShelfModel.Sample) => q0 _ _ (q42 (q49.run q91)) (q50 q91) :); (Transfer.doneBase q49.stage _
        (Transfer.finish _ _ q90 q92) :) :); (Transfer.discharge _ _ q39 _ _ q48 q94 :) :); (Transfer.dischargeProof _ _ _ (id (Eq.symm (opack_apply q15 i))) _ (Transfer.tr_eq _ _ q39 q40 _ _ q21 q38) q95 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q97 :) :); (Transfer.discharge _ _ q11 _ _ q7 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q100 :)
      exact Transfer.doneClose _ _ q102); rename_i qc0; clear I i qc0 k; intro I _ i capture k); rfl

@[simp] theorem boxed_slot_pair (h : IsInternal D) (i : I) (k : D i) :
    ibox (h.slot (h.pair i k)) = ibox k := by
  obtain ⟨_,rfl⟩ := h
  (suffices q0 : ∀ {I : Type u} (w : I → Type v) (i : I) (capture : w i = (fun (x : I) => w x) i) (k : w i) (capture_1 : (fun (x : I) => w x) (Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast
     (itransport._proof_1.{v} (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
     (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) => w x) i), capture⟩ k)) k))) = w (Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast (itransport._proof_1.{v} (Sigma.mk (β := fun
     (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (w i))
     ((fun (x : I) => w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k)))), { type := w (Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast
                                                                                                                                                (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k))), val := (cast
                                                                                                                                                (α := (fun (x : I) => w x) (Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) =>
                                                                                                                                                w x) i (cast (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k))))
                                                                                                                                                (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit ((fun (x : I) => w x) (Sigma.fst (β := fun (x : I) => w x)
                                                                                                                                                (Sigma.mk (β := fun (x : I) => w x) i (cast (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k)))))
                                                                                                                                                (w (Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast
                                                                                                                                                (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k)))), capture_1⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 })
                                                                                                                                                (Sigma.snd (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast
                                                                                                                                                (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k)))))
                                                                                                                                                (Sigma.snd (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast
                                                                                                                                                (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k))) : w
                                                                                                                                                (Sigma.fst (β := fun (x : I) => w x) (Sigma.mk (β := fun (x : I) => w x) i (cast
                                                                                                                                                (itransport._proof_1.{v} (Sigma.mk (β := fun
                                                                                                                                                (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) =>
                                                                                                                                                ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
                                                                                                                                                (ρ : PUnit.{1}) => Type v) PUnit.unit (w i)) ((fun (x : I) =>
                                                                                                                                                w x) i), capture⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // Eq.{v + 2} (α := Type v) ρ.1.2 ρ.2 }) k)) k)))) : GermKit.D.{v} } = { type := w i, val := k } from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fun (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) => ρ.1.2 → ρ.2
      let q9 := GermKit.U.standard (Type v)
      let q10 := Arr I q9
      have q14 := @Exists.intro (Obj.El q10) (fun g => ieval qi1 = ieval g) qi1 rfl
      let q19 := fun (ρ : Sigma q4) => ρ.1.1.2
      let q22 := opack (ieval qi1)
      let q38 := ieval qi1 i
      let q39 := ieval q22 i
      let q52 := pair q14 i k
      let q53 := index q52
      have q72 := Eq.symm (opack_apply q14 i)
      let q73 := itransport q38 q39 q72 k
      let q83 := fun (ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v) => ρ.1.2 = ρ.2
      let q84 := Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q9 Transfer.Prog.empty q38) q39
      let q88 := fun (ρ : (_ : PUnit.{1}) × Type u) => ρ.2 → Type v
      let q98 := ieval (opack (ieval qi1)) q53
      let q99 := ieval qi1 q53
      let q105 := slot q14 q52
      let q144 := ISigma.snd q52
      have q145 := itransport._proof_2 _ _ (opack_apply q14 q53) q144
      have q154 := opack_apply q14 q53
      have q178 := fun (q1 : ShelfModel.Stage) => have q176 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.rep_readType _ q4 _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 (Type (v + 1)) (Type v))) :); have q175 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q2
        (q6.run i) → Type v) (q8 : Rep q6.stage qi1 q7) => have q173 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run i))) (q13 : Rep q11.stage i q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q6) q11) :); have q16 := (@Transfer.tr_std q11.stage (Type (v + 1)) (Type v) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q9 _ (fun i => Type v) q15 q16 :); have q18 := (Transfer.Prog.models_push _ q4 q10 _ qi1 _ (fun i => q7 (q11.run i)) q17
        (Rep.reidx q8 q11) :); have q20 := (Transfer.Prog.models_push _ q19 I _ i _ q12 q18 q13 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 i) _ q20 :); have q33 := (fun (q23 : Obj.El I)
        (q24 : Reidx q11.stage) (q25 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
        (q6.run (q11.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q24) :); have q28 := (@Transfer.tr_std q24.stage (Type (v + 1)) (Type v) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q9 _ (fun i => Type v) q27 q28 :); have q30 := (Transfer.Prog.models_push _ q4 q10 _ qi1 _ (fun i => q7 (q11.run
        (q24.run i))) q29 (Rep.reidx (Rep.reidx q8 q11) q24) :); have q31 := (Transfer.Prog.models_push _ q19 I _ q23 _ q25 q30 q26 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q23) _ q31 :) :); have q34 := (opack_rep _ _
        (ieval qi1) _ _ (fun i x => q7 (q11.run i) x) (Rep.reidx (Rep.reidx q3 q6) q11) q16 q33 :); have q35 := (Transfer.Prog.models_push _ q4 (Arr I (fixed (Type v))) _ q22 _ (fun i x => q7 (q11.run i) x)
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q15 q16) q34 :); have q36 := (Transfer.Prog.models_push _ q19 I _ i _ q12 q35 q13 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q22 i) _ q36 :);
        have q171 := (fun (q40 : Reidx q11.stage) (q41 : ∀ (i : ShelfModel.Sample), q7 (q11.run (q40.run i)) (q12 (q40.run i)) = q7 (q11.run (q40.run i)) (q12 (q40.run i))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q11.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q40) :); have q43 := (@Transfer.tr_std q40.stage (Type (v + 1))
        (Type v) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q9 _ (fun i => Type v) q42 q43 :); have q45 := (Transfer.Prog.models_push _ q4 q10 _ qi1 _ (fun i => q7 (q11.run
        (q40.run i))) q44 (Rep.reidx (Rep.reidx q8 q11) q40) :); have q46 := (Transfer.Prog.models_push _ q19 I _ i _ (fun i => q12 (q40.run i)) q45 (Rep.reidx q13 q40) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q9 qi1 i) _ q46 :); have q170 : (∀ (q48 : Reidx q40.stage) (q49 : (i : ShelfModel.Sample) → q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run
                                                 (q48.run i)))), Rep q48.stage k q49 → Transfer.Need q48.stage ShelfModel.Stage.first (ibox q105 = ibox k)) := (fun (q48 : Reidx q40.stage) (q49 : (i : ShelfModel.Sample) → q7 (q11.run
        (q40.run (q48.run i))) (q12 (q40.run (q48.run i)))) => let q51 := (fun i => q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run (q48.run i))) :); fun (q50 : Rep q48.stage k q49) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q11) q40) q48 :); have q55 := (@Transfer.tr_std q48.stage (Type (v + 1)) (Type v) :); have q67 := (fun (q56 : Obj.El I) (q57 : Reidx q48.stage) (q58 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q40.run (q48.run
        (q57.run i)))))) (q59 : Rep q57.stage q56 q58) => have q60 := (@Transfer.tr_std q57.stage (Type (v + 1)) (Type v) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
        (q6.run (q11.run (q40.run (q48.run (q57.run i)))))) (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ I _ q54 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
        (v + 1))) _ q9 _ (fun i => Type v) q61 q60 :); have q63 := (Rep.reidx (@Rep.reidx _ q10 _ qi1 _ (Rep.reidx (Rep.reidx q8 q11) q40) q48) q57 :); have q64 := (Transfer.Prog.models_push _ q4 q10 _ qi1 _ (fun i => q7 (q11.run (q40.run
        (q48.run (q57.run i))))) q62 q63 :); have q65 := (Transfer.Prog.models_push _ q19 I _ q56 _ q58 q64 q59 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q56) _ q65 :) :); let q68 := (fun i x => q7 (q11.run (q40.run
        (q48.run i))) x :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q11.run (q40.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q54 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q9 _ (fun i => Type v) q69 q55 :); have q71 := (Transfer.Prog.models_push _ q4 q10 _ (opack (ieval qi1)) _ q68 q70 (opack_rep _ _
        (ieval qi1) _ _ q68 q54 q55 q67) :); have q75 := (fun (q74 : ShelfModel.Sample) => q41 (q48.run q74) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 i) _ (@Transfer.Prog.models_push _ _ q19 I _ i _ _
        (@Transfer.Prog.models_push _ _ q4 q10 _ qi1 _ _ q70 (@Rep.reidx _ q10 _ qi1 _ (Rep.reidx (Rep.reidx q8 q11) q40) q48)) (@Rep.reidx _ I _ i _ (Rep.reidx q13 q40) q48)) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) q9 _ q38 _ q51 (@Transfer.Prog.models_empty q48.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q69 q55 :);
        have q79 := (Transfer.Prog.models_push _ q4 (Arr I (fixed (Type v))) _ q22 _ q68 q78 (opack_rep _ _ (ieval qi1) _ _ q68 q54 q55 q67) :); have q80 := (Transfer.Prog.models_push _ q19 I _ i _ (fun i => q12 (q40.run (q48.run i))) q79
        (Rep.reidx (Rep.reidx q13 q40) q48) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q22 i) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type v) q9 _ q39 _ q51 q77 q81 :);
        have q85 := (@Transfer.Prog.models_assumeProof q48.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) q83 (q38 = q39) q84 q72 (fun i => ⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run (q48.run i)))⟩, q7 (q11.run (q40.run
        (q48.run i))) (q12 (q40.run (q48.run i)))⟩) q75 q82 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q38 _ k _ q49 q85 q50 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q72 k) _ q86 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q12 (q40.run (q48.run i))) (@Transfer.Prog.models_push _ _ q88 _ _ q22 _ q68 q69 (opack_rep _ _ (ieval qi1) _ _ q68 q54 q55 q67)) (Rep.reidx
        (Rep.reidx q13 q40) q48) :); have q90 := (@Transfer.Prog.models_push q48.stage ((ρ : Sigma q88) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q39 (Transfer.Prog.push (Sigma q88) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) q88
        (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q22) i) q73 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q40.run (q48.run i))))⟩, fun x => q7 (q11.run
        (q40.run (q48.run i))) x⟩, q12 (q40.run (q48.run i))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run (q48.run i)))⟩, q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run
        (q48.run i)))⟩, q41 (q48.run i)⟩, q49 i⟩) (q49 i)) q89 q87 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q22 i q73) _ q90 :); have q92 := (Transfer.Prog.models_push _ q88 (Arr I (fixed
        (Type v))) _ q22 _ q68 q69 (opack_rep _ _ (ieval qi1) _ _ q68 q54 q55 q67) :); have q93 := (@Transfer.Prog.models_push q48.stage (Sigma q88) (fun ρ => Sigma ρ.2) (ISigma q22) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) q88 (Arr I
        (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q22) q52 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q40.run (q48.run i))))⟩, fun x => q7 (q11.run (q40.run
        (q48.run i))) x⟩) (fun i => ⟨q12 (q40.run (q48.run i)), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run (q48.run i)))⟩, q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run (q48.run i)))⟩, q41
        (q48.run i)⟩, q49 i⟩) (q49 i)⟩) q92 q91 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q22 q52) _ q93 :); have q95 := (@Transfer.Prog.models_push q48.stage (Sigma q4) q19 I (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) q4 q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) q9) (opack (ieval qi1))) q53 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q40.run (q48.run i))))⟩, Type v⟩, fun x => q7 (q11.run (q40.run (q48.run i))) x⟩) (fun (i : ShelfModel.Sample) => Sigma.fst
        (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run i))))) => q7 (q11.run (q40.run (q48.run i))) x) (Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run i))))) => q7 (q11.run (q40.run (q48.run i))) x) (q12 (q40.run
        (q48.run i))) (cast (itransport._proof_1.{v} (Sigma.mk (β := fun (ρ : Subtype q83) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run
        (q40.run (q48.run i))) (q12 (q40.run (q48.run i))))) (q7 (q11.run (q40.run (q48.run i))) (q12 (q40.run (q48.run i)))), q41 (q48.run i)⟩ (q49 i))) (q49 i)))) q71 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q9 (opack (ieval qi1)) q53) _ q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q53) _ (@Transfer.Prog.models_push _ _ q19 I _ q53 _ _
        (@Transfer.Prog.models_push _ _ q4 q10 _ qi1 _ _ q70 (@Rep.reidx _ q10 _ qi1 _ (Rep.reidx (Rep.reidx q8 q11) q40) q48)) q94) :); have q168 := (fun (q100 : Reidx q48.stage) => have q104 := (fun (q102 : ShelfModel.Sample) =>
        itransport._proof_1 (⟨⟨⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run (q100.run q102)))) (q12 (q40.run (q48.run (q100.run q102))))⟩, q7 (q11.run (q40.run (q48.run (q100.run q102)))) (q12 (q40.run (q48.run (q100.run q102))))⟩, q41
        (q48.run (q100.run q102))⟩, q49 (q100.run q102)⟩) :); fun (q101 : ∀ (i : ShelfModel.Sample), q7 (q11.run (q40.run (q48.run (q100.run i)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7
        (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (q104 i) (q49 (q100.run i)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run
        (q100.run i)))) x)) = q7 (q11.run (q40.run (q48.run (q100.run i)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run
        (q100.run i)))) (cast (q104 i) (q49 (q100.run i)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x))) => have q106 := (@Transfer.tr_std q100.stage (Type
        (v + 1)) (Type v) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) (@Transfer.Prog.models_empty q100.stage)
        (@Rep.reidx _ _ _ I _ q54 q100) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q9 _ (fun i => Type v) q107 q106 :); have q109 := (Rep.reidx (@Rep.reidx _ q10 _ qi1 _
        (Rep.reidx (Rep.reidx q8 q11) q40) q48) q100 :); have q110 := (Transfer.Prog.models_push _ q4 q10 _ qi1 _ (fun i => q7 (q11.run (q40.run (q48.run (q100.run i))))) q108 q109 :); have q121 := (fun (q111 : Obj.El I)
        (q112 : Reidx q100.stage) (q113 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q40.run (q48.run (q100.run (q112.run i))))))) (q114 : Rep q112.stage q111 q113) => have q115 := (@Transfer.tr_std q112.stage (Type (v + 1))
        (Type v) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q11.run (q40.run (q48.run (q100.run (q112.run i))))))) (@Transfer.Prog.models_empty q112.stage)
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q54 q100) q112) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q9 _ (fun i => Type v) q116 q115 :);
        have q118 := (Transfer.Prog.models_push _ q4 q10 _ qi1 _ (fun i => q7 (q11.run (q40.run (q48.run (q100.run (q112.run i)))))) q117 (@Rep.reidx _ q10 _ qi1 _ q109 q112) :);
        have q119 := (Transfer.Prog.models_push _ q19 I _ q111 _ q113 q118 q114 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q111) _ q119 :) :); let q122 := (fun i x => q7 (q11.run (q40.run (q48.run (q100.run i)))) x :);
        have q123 := (opack_rep _ _ (ieval qi1) _ _ q122 (@Rep.reidx _ _ _ I _ q54 q100) q106 q121 :); have q124 := (Transfer.Prog.models_push _ q88 (Arr I (fixed (Type v))) _ q22 _ q122 q107 q123 :); have q126 := (fun
        (q125 : ShelfModel.Sample) => q41 (q48.run (q100.run q125)) :); let q127 := (fun i => q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i)))) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) q9 _ q38 _ q127 (@Transfer.Prog.models_empty q100.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (@ieval._proof_1 I q9 qi1 i) _ (@Transfer.Prog.models_push _ _ q19 I _ i _ _ q110 (@Rep.reidx _ I _ i _ (Rep.reidx
        (Rep.reidx q13 q40) q48) q100))) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q22 i) _ (@Transfer.Prog.models_push _ _ q19 I _ i _ _ (@Transfer.Prog.models_push _ _ q4 _ _ q22 _ q122
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q107 q106) q123) (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q13 q40) q48) q100)) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type v) q9 _ q39 _ q127 q128 q129 :);
        have q131 := (@Transfer.Prog.models_assumeProof q100.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) q83 (q38 = q39) q84 q72 (fun i => ⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run
        (q100.run i))))⟩, q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))⟩) q126 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q38 _ k _ (fun i => q49 (q100.run i)) q131
        (Rep.reidx q50 q100) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q72 k) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q12 (q40.run (q48.run
        (q100.run i)))) q124 (@Rep.reidx _ I _ i _ (Rep.reidx (Rep.reidx q13 q40) q48) q100) :); have q135 := (@Transfer.Prog.models_push q100.stage ((ρ : Sigma q88) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q39 (Transfer.Prog.push (Sigma q88)
        (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) q88 (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q22) i) q73 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))⟩, fun x => q7 (q11.run (q40.run (q48.run (q100.run i)))) x⟩, q12 (q40.run (q48.run (q100.run i)))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q7
        (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))⟩, q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))⟩, q41 (q48.run (q100.run i))⟩, q49 (q100.run i)⟩) (q49
        (q100.run i))) q134 q133 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q22 i q73) _ q135 :); have q137 := (@Transfer.Prog.models_push q100.stage (Sigma q88) (fun ρ => Sigma ρ.2) (ISigma q22)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) q88 (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q22) q52 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run
        (q40.run (q48.run (q100.run i)))))⟩, fun x => q7 (q11.run (q40.run (q48.run (q100.run i)))) x⟩) (fun i => ⟨q12 (q40.run (q48.run (q100.run i))), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run (q100.run i))))
        (q12 (q40.run (q48.run (q100.run i))))⟩, q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))⟩, q41 (q48.run (q100.run i))⟩, q49 (q100.run i)⟩) (q49 (q100.run i))⟩) q124 q136 :);
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q22 q52) _ q137 :); let q139 := (fun (i : ShelfModel.Sample) => Sigma.fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run
        (q40.run (q48.run (q100.run i)))) x) (Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (α := q7 (q11.run
        (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))) (itransport._proof_1.{v} (Sigma.mk (β := fun (ρ : Subtype q83) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun
        (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i)))))) (q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))), q41 (q48.run
        (q100.run i))⟩ (q49 (q100.run i)))) (q49 (q100.run i)))) :); have q140 := (@Transfer.Prog.models_push q100.stage (Sigma q4) q19 I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) q4 q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q9) qi1) q53 (fun i => ⟨⟨⟨PUnit.unit, q2
        (q6.run (q11.run (q40.run (q48.run (q100.run i)))))⟩, Type v⟩, q7 (q11.run (q40.run (q48.run (q100.run i))))⟩) q139 q110 q138 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 qi1 q53) _ q140 :);
        let q142 := (fun (i : ShelfModel.Sample) => q7 (q11.run (q40.run (q48.run (q100.run i)))) (Sigma.fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x)
        (Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (α := q7 (q11.run (q40.run (q48.run (q100.run i))))
        (q12 (q40.run (q48.run (q100.run i))))) (itransport._proof_1.{v} (Sigma.mk (β := fun (ρ : Subtype q83) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Type v) PUnit.unit (q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i)))))) (q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))), q41 (q48.run (q100.run i))⟩ (q49
        (q100.run i)))) (q49 (q100.run i))))) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type v) q9 _ q99 _ q142 (@Transfer.Prog.models_empty q100.stage) q141 :); have q146 := (opack_rep _ _ (ieval qi1) _ _ q122
        (@Rep.reidx _ _ _ I _ q54 q100) q106 q121 :); have q147 := (Transfer.Prog.models_push _ q4 q10 _ (opack (ieval qi1)) _ q122 q108 q146 :); have q148 := (@Transfer.Prog.models_push q100.stage (Sigma q4) q19 I (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) q4 q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) q9) (opack (ieval qi1))) q53 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))⟩, Type v⟩, fun x => q7 (q11.run (q40.run (q48.run (q100.run i)))) x⟩) q139 q147 q138 :);
        have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9 (opack (ieval qi1)) q53) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type v) q9 _ q98 _ q142 (@Transfer.Prog.models_empty q100.stage) q149 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Type v) q9 _ q99 _ q142 q150 q141 :); have q152 := (@Transfer.Prog.models_assumeProof q100.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) q83 (q98 = q99) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q9 Transfer.Prog.empty q98) q99) (opack_apply q14 q53) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run (q40.run (q48.run (q100.run i)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) =>
        q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (q104 i) (q49 (q100.run i)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run
        (q100.run i)))) x)))) (q7 (q11.run (q40.run (q48.run (q100.run i)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run
        (q100.run i)))) (cast (q104 i) (q49 (q100.run i)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x)))) q101 q151 :);
        have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.snd._proof_1 I q22 q52) _ q137 :); have q155 := (@Transfer.Prog.models_push q100.stage (Subtype q83) (fun ρ => ρ.1.1.2) q98 (Transfer.Prog.assumeProof
        ((_ : (_ : PUnit.{1}) × Type v) × Type v) q83 (q98 = q99) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q9 Transfer.Prog.empty q98) q99) q154) q144 (fun
        (i : ShelfModel.Sample) => ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run (q40.run (q48.run (q100.run i)))) ((Sigma.mk (β := fun (x : q2 (q6.run
        (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (q104 i) (q49 (q100.run i)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run
        (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x)))) (q7 (q11.run (q40.run (q48.run (q100.run i)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run
        (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (q104 i) (q49 (q100.run i)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run
        (q100.run i)))) x))), q101 i⟩) (fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (Sigma.mk (β := fun (x : q2 (q6.run
        (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (α := q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run
        (q100.run i))))) (itransport._proof_1.{v} (Sigma.mk (β := fun (ρ : Subtype q83) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run
        (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i)))))) (q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))), q41 (q48.run (q100.run i))⟩ (q49 (q100.run i)))) (q49
        (q100.run i))))) q152 q153 :); have q159 := (fun (q156 : ShelfModel.Sample) => have q157 := (itransport._proof_1 (⟨⟨⟨⟨PUnit.unit, q7 (q11.run (q40.run (q48.run (q100.run q156)))) (q12 (q40.run (q48.run (q100.run q156))))⟩, q7
        (q11.run (q40.run (q48.run (q100.run q156)))) (q12 (q40.run (q48.run (q100.run q156))))⟩, q41 (q48.run (q100.run q156))⟩, q49 (q100.run q156)⟩) :); (itransport._proof_1 (Sigma.mk (β := fun (ρ : Subtype q83) => ρ.1.1.2) ⟨Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run (q40.run (q48.run (q100.run q156)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run
        (q100.run q156)))))) => q7 (q11.run (q40.run (q48.run (q100.run q156)))) x) (q12 (q40.run (q48.run (q100.run q156)))) (cast q157 (q49 (q100.run q156)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run
        (q100.run q156)))))) => q7 (q11.run (q40.run (q48.run (q100.run q156)))) x)))) (q7 (q11.run (q40.run (q48.run (q100.run q156)))) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run q156)))))) => q7 (q11.run
        (q40.run (q48.run (q100.run q156)))) x) (q12 (q40.run (q48.run (q100.run q156)))) (cast q157 (q49 (q100.run q156)))).fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run q156)))))) => q7 (q11.run (q40.run (q48.run
        (q100.run q156)))) x))), q101 q156⟩ ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run q156)))))) => q7 (q11.run (q40.run (q48.run (q100.run q156)))) x) (q12 (q40.run (q48.run (q100.run q156)))) (cast q157
        (q49 (q100.run q156)))).snd (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run q156)))))) => q7 (q11.run (q40.run (q48.run (q100.run q156)))) x))) :) :); have q160 := (@Transfer.Prog.models_push q100.stage
        ((_ : PUnit.{1}) × Type v) (fun ρ => ρ.2) q99 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q9 Transfer.Prog.empty q99) q105 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run
        (q40.run (q48.run (q100.run i)))) (Sigma.fst (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run
        (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (α := q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i)))))
        (itransport._proof_1.{v} (Sigma.mk (β := fun (ρ : Subtype q83) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type v) => Type v) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type v) PUnit.unit (q7 (q11.run (q40.run (q48.run
        (q100.run i)))) (q12 (q40.run (q48.run (q100.run i)))))) (q7 (q11.run (q40.run (q48.run (q100.run i)))) (q12 (q40.run (q48.run (q100.run i))))), q41 (q48.run (q100.run i))⟩ (q49 (q100.run i)))) (q49 (q100.run i))))))) (fun
        (i : ShelfModel.Sample) => cast (q159 i) ((Sigma.mk (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x) (q12 (q40.run (q48.run (q100.run i)))) (cast (q104 i)
        (q49 (q100.run i)))).snd (β := fun (x : q2 (q6.run (q11.run (q40.run (q48.run (q100.run i)))))) => q7 (q11.run (q40.run (q48.run (q100.run i)))) x))) q143 (Transfer.Prog.rep_read _ _ _ _ _ q145 _ q155) :);
        have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q99 q105) _ q160 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q38 k) _ (@Transfer.Prog.models_push _ _ _ q38 _ k _ _ q128 (Rep.reidx q50 q100)) :);
        have q163 := (Transfer.tr_eq _ _ (ibox q105) (ibox k) _ _ q161 q162 :); have q166 := (fun (q164 : ShelfModel.Sample) => q0 _ _ (q41 (q48.run (q100.run q164))) _ (q101 q164) :); (Transfer.doneBase q100.stage _
        (Transfer.finish _ _ q163 q166) :) :); (Transfer.dischargeProof _ _ _ (id (opack_apply q14 q53)) _ (Transfer.tr_eq _ _ q98 q99 _ _ q96 q97) q168 :) :); (Transfer.discharge _ _ q38 _ _ q47 q170 :) :); (Transfer.dischargeProof _ _ _
        (id (Eq.symm (opack_apply q14 i))) _ (Transfer.tr_eq _ _ q38 q39 _ _ q21 q37) q171 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q6) q173 :) :); (Transfer.discharge _ _ q10 _ _ q5 q175 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q176 :)
      exact Transfer.doneClose _ _ q178); rename_i qc0; clear I i qc0 k; intro I _ i capture k capture); rfl

theorem slot_pair (h : IsInternal D) (i : I) (k : D i) :
    (⟨index (h.pair i k), h.slot (h.pair i k)⟩ : Σ j, D j) = ⟨i,k⟩ := by
  let aux {i j : I} {x : D i} {y : D j} (h : i = j) (e : ibox x = ibox y) :
      (⟨i,x⟩ : Σ j, D j) = ⟨j,y⟩ := by subst j; rw [ibox_inj e]
  apply aux (index_pair ..) (boxed_slot_pair ..)

theorem apply_pair (h : IsInternal D) {β : Sort w} (f : ∀ i, D i → β)
    (i : I) (k : D i) :
    f (index (h.pair i k)) (h.slot (h.pair i k)) = f i k :=
  congrArg (fun p : Σ j, D j => f p.1 p.2) (slot_pair ..)

@[simp] theorem pair_slot (h : IsInternal D) (p : Extend D) :
    h.pair (index p) (h.slot p) = p := by
  obtain ⟨_,rfl⟩ := h
  (suffices q0 : ∀ {I : Type u} (w : I → Type v) (p : (x : I) × w x) (capture : w p.fst = (fun x => w x) p.fst) (capture_1 : (fun x => w x) p.fst = w p.fst), ⟨p.fst, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, w p.fst⟩, (fun x =>
     w x) p.fst⟩, capture⟩, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, (fun x => w x) p.fst⟩, w p.fst⟩, capture_1⟩, p.snd⟩) p.snd⟩) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, (fun x =>
     w x) p.fst⟩, w p.fst⟩, capture_1⟩, p.snd⟩) p.snd)⟩ = p from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard (Type u)
      let q6 := GermKit.U.standard (Type (v + 1))
      let q7 := GermKit.U.standard (Type v)
      let q13 := Arr I q7
      let q28 := Arr I (fixed (Type v))
      let q29 := opack (ieval qi1)
      have q35 := @Exists.intro (Obj.El q13) (fun g => ieval qi1 = ieval g) qi1 rfl
      let q36 := index p
      let q56 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) q7
      let q57 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 q56 qi1
      let q61 := ieval qi1 q36
      let q62 := ieval q29 q36
      let q65 := opack (ieval qi1)
      let q88 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q13 q56 q65
      let q91 := ieval q65 q36
      have q95 := Eq.symm (opack_apply q35 q36)
      let q96 := slot q35 p
      let q97 := itransport q61 q62 q95 q96
      let q116 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q28 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) q29
      let q128 := Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q7 Transfer.Prog.empty q61) q62
      have q130 := itransport._proof_2 _ _ (opack_apply q35 q36) (ISigma.snd p)
      let q136 := Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q7 Transfer.Prog.empty q91) q61
      have q139 := opack_apply q35 q36
      have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q155 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → Type v) (q12 : Rep q10.stage qi1 q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q15 := (@Transfer.tr_std q10.stage (Type (v + 1)) (Type v) :); have q26 := (fun (q16 : Obj.El I) (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → q2
        (q10.run (q17.run i))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
        (Rep.reidx q3 q10) q17) :); have q21 := (@Transfer.tr_std q17.stage (Type (v + 1)) (Type v) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q20 q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q17.run i)) q22 (Rep.reidx q12 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ q18 q23 q19 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 qi1 q16) _ q24 :) :); have q27 := (opack_rep _ _ (ieval qi1) _ _ _ (Rep.reidx q3 q10) q15 q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q28 _ q29 _
        (fun i x => q11 i x) q14 q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q30 :); have q153 := (fun (q32 : Reidx q10.stage) (q33 : (i : ShelfModel.Sample) → (x : q2 (q10.run (q32.run i))) × q11
        (q32.run i) x) (q34 : Rep q32.stage p q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q10) q32) :);
        have q38 := (@Transfer.tr_std q32.stage (Type (v + 1)) (Type v) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q32.run i)) q39 (Rep.reidx q12 q32) :); have q51 := (fun (q41 : Obj.El I) (q42 : Reidx q32.stage) (q43 : (i : ShelfModel.Sample) → q2 (q10.run (q32.run (q42.run i))))
        (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q32.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q32) q42) :); have q46 := (@Transfer.tr_std q42.stage (Type (v + 1)) (Type v) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q45 q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q32.run (q42.run i))) q47 (Rep.reidx (Rep.reidx q12 q32) q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q41 _ q43 q48 q44 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 qi1 q41) _ q49 :) :); have q52 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q32.run i) x) (Rep.reidx
        (Rep.reidx q3 q10) q32) q38 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q28 _ q29 _ (fun i x => q11 (q32.run i) x) q37 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2)
        (ISigma q29) _ p _ q33 q53 q34 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q29 p) _ q54 :); have q58 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type
        (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I q57 q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q32.run i))⟩, Type v⟩, q11 (q32.run i)⟩) (fun i => (q33 i).fst) q40 q55 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q7 qi1 q36) _ q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q29 q36) _ (@Transfer.Prog.models_push _ _ _ I _ q36 _ _ (@Transfer.Prog.models_push _ _ _ q28 _ q29 _ _
        (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q37 q38) q52) q55) :); have q151 := (fun (q63 : Reidx q32.stage) (q64 : ∀ (i : ShelfModel.Sample), q11 (q32.run (q63.run i)) (q33 (q63.run i)).fst = q11 (q32.run (q63.run i)) (q33
        (q63.run i)).fst) => have q66 := (@Transfer.tr_std q63.stage (Type (v + 1)) (Type v) :); have q79 := (fun (q67 : Obj.El I) (q68 : Reidx q63.stage) (q69 : (i : ShelfModel.Sample) → q2 (q10.run (q32.run (q63.run (q68.run i)))))
        (q70 : Rep q68.stage q67 q69) => have q71 := (@Transfer.tr_std q68.stage (Type (v + 1)) (Type v) :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q32) q63) q68 :); have q73 := (Transfer.Prog.models_push _
        (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q32.run (q63.run (q68.run i))))) (@Transfer.Prog.models_empty q68.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i =>
        Type v) q73 q71 :); have q75 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q32) q63) q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q32.run (q63.run (q68.run i)))) q74 q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q67 _ q69 q76 q70 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 qi1 q67) _ q77 :) :); have q80 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q32.run
        (q63.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q32) q63) q66 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q32.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q32) q63) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q81 q66 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ q65 _ (fun i x => q11 (q32.run (q63.run i)) x) q82 q80 :); have q84 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11 (q32.run (q63.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q32) q63) q66 q79 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q28 _ q29 _ (fun i x => q11 (q32.run (q63.run i)) x) q81 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) (ISigma q29) _ p _ (fun i => q33
        (q63.run i)) q85 (Rep.reidx q34 q63) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q29 p) _ q86 :); have q89 := (@Transfer.Prog.models_push q63.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type
        (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I q88 q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q32.run (q63.run i)))⟩, Type v⟩, fun x => q11 (q32.run (q63.run i)) x⟩) (fun i => (q33 (q63.run i)).fst) q83 q87 :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 q65 q36) _ q89 :); have q92 := (Transfer.tr_eq _ _ q91 q61 _ _ q90 (@Transfer.Prog.rep_read _ _ _ _ _ q7 (@ieval._proof_1 I q7 qi1 q36) _
        (@Transfer.Prog.models_push _ _ _ I q57 q36 _ _ (@Transfer.Prog.models_push _ _ _ q13 q56 qi1 _ _ q82 (Rep.reidx (Rep.reidx q12 q32) q63)) q87)) :); have q149 := (fun (q93 : Reidx q63.stage) (q94 : ∀ (i : ShelfModel.Sample), q11
        (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst = q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst) => have q98 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q32) q63) q93 :);
        let q99 := (q93.stage :); have q111 := (fun (q100 : Obj.El I) (q101 : Reidx q99) (q102 : (i : ShelfModel.Sample) → q2 (q10.run (q32.run (q63.run (q93.run (q101.run i)))))) (q103 : Rep q101.stage q100 q102) =>
        have q104 := (@Transfer.tr_std q101.stage (Type (v + 1)) (Type v) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q32.run (q63.run (q93.run (q101.run i))))))
        (@Transfer.Prog.models_empty q101.stage) (@Rep.reidx q99 q4 _ I _ q98 q101) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q105 q104 :); have q107 := (Rep.reidx
        (@Rep.reidx _ q13 _ qi1 _ (Rep.reidx (Rep.reidx q12 q32) q63) q93) q101 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q32.run (q63.run (q93.run (q101.run i))))) q106 q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q100 _ q102 q108 q103 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 qi1 q100) _ q109 :) :); have q112 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q11
        (q32.run (q63.run (q93.run i))) x) q98 (@Transfer.tr_std q99 (Type (v + 1)) (Type v)) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q32.run (q63.run (q93.run i)))))
        (@Transfer.Prog.models_empty q99) q98 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q28 _ q29 _ (fun i x => q11 (q32.run (q63.run (q93.run i))) x) q113 q112 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ISigma.fst._proof_1 I q29 p) _ (@Transfer.Prog.models_push q99 _ _ _ _ p _ _ q114 (@Rep.reidx _ _ _ p _ (Rep.reidx q34 q63) q93)) :); have q117 := (@Transfer.Prog.models_push q99 ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v))
        (fun ρ => ρ.1.2) I q116 q36 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q32.run (q63.run (q93.run i))))⟩, fun x => q11 (q32.run (q63.run (q93.run i))) x⟩) (fun i => (q33 (q63.run (q93.run i))).fst) q114 q115 :); have q119 := (fun
        (q118 : ShelfModel.Sample) => q64 (q93.run q118) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) q6 _ q7 _ (fun i => Type v) q113 (@Transfer.tr_std q99 (Type (v + 1)) (Type v)) :); have q121 := (Rep.reidx
        (Rep.reidx (Rep.reidx q12 q32) q63) q93 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ qi1 _ (fun i => q11 (q32.run (q63.run (q93.run i)))) q120 q121 :); have q123 := (@Transfer.Prog.models_push q99
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I q57 q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q32.run (q63.run (q93.run i))))⟩, Type v⟩, q11 (q32.run (q63.run (q93.run i)))⟩) (fun i => (q33
        (q63.run (q93.run i))).fst) q122 q115 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 qi1 q36) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ q61 _ (fun i => q11 (q32.run
        (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst) (@Transfer.Prog.models_empty q99) q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q29 q36) _
        (@Transfer.Prog.models_push q99 _ _ I _ q36 _ _ (@Transfer.Prog.models_push q99 _ _ q28 _ q29 _ _ (@Transfer.Prog.models_push q99 _ _ q6 _ _ _ _ q113 (@Transfer.tr_std q99 (Type (v + 1)) (Type v))) q112) q115) :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ q62 _ (fun i => q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst) q125 q126 :); have q129 := (@Transfer.Prog.models_assumeProof q99
        ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q61 = q62) q128 q95 (fun i => ⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run
        (q93.run i))).fst⟩) q119 q127 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ q65 _ (fun i x => q11 (q32.run (q63.run (q93.run i))) x) q120 (@opack_rep q99 I q7 _ _ _ _ q98 (@Transfer.tr_std q99 (Type
        (v + 1)) (Type v)) q111) :); have q132 := (@Transfer.Prog.models_push q99 ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I q88 q36 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q32.run (q63.run
        (q93.run i))))⟩, Type v⟩, fun x => q11 (q32.run (q63.run (q93.run i))) x⟩) (fun i => (q33 (q63.run (q93.run i))).fst) q131 q115 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 q65 q36) _ q132 :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ q91 _ (fun i => q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst) (@Transfer.Prog.models_empty q99) q133 :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ q61 _ (fun i => q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst) q134 q124 :); have q137 := (@Transfer.Prog.models_assumeProof q99
        ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q91 = q61) q136 (opack_apply q35 q36) (fun i => ⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run
        (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩) q94 q135 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.snd._proof_1 I q29 p) _ (@Transfer.Prog.models_push q99 _ _ _ q116 p _ _ q114 (@Rep.reidx _ _ _ p _
        (Rep.reidx q34 q63) q93)) :); have q140 := (@Transfer.Prog.models_push q99 ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q91 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v)
        (fun ρ => ρ.1.2 = ρ.2) (q91 = q61) q136 q139) (ISigma.snd p) (fun i => ⟨⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run
        (q93.run i))).fst⟩, q94 i⟩) (fun i => (q33 (q63.run (q93.run i))).snd) q137 q138 :); have q141 := (@Transfer.Prog.models_push q99 ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q61
        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q61 = q62) q128 q95) q96 (fun i => ⟨⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run
        (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q64 (q93.run i)⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run (q93.run i)))
        (q33 (q63.run (q93.run i))).fst⟩, q94 i⟩, (q33 (q63.run (q93.run i))).snd⟩) (q33 (q63.run (q93.run i))).snd) q129 (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q140) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _
        (itransport._proof_2 _ _ q95 q96) _ q141 :); have q143 := (@Transfer.Prog.models_push q99 ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q62 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I q116 q36) q97 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q32.run (q63.run (q93.run i))))⟩, fun x => q11 (q32.run (q63.run (q93.run i))) x⟩, (q33 (q63.run
        (q93.run i))).fst⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q64
        (q93.run i)⟩, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q94 i⟩, (q33 (q63.run
        (q93.run i))).snd⟩) (q33 (q63.run (q93.run i))).snd⟩) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run (q93.run i))).fst⟩, q11 (q32.run (q63.run (q93.run i))) (q33 (q63.run
        (q93.run i))).fst⟩, q94 i⟩, (q33 (q63.run (q93.run i))).snd⟩) (q33 (q63.run (q93.run i))).snd)) q117 q142 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q29 q36 q97) _ q143 :); have q145 := (Transfer.tr_eq
        (Extend (ieval qi1)) _ (pair q35 q36 q96) _ _ _ q144 (@Rep.reidx _ _ _ p _ (Rep.reidx q34 q63) q93) :); have q147 := (fun (q146 : ShelfModel.Sample) => q0 _ _ (q64 (q93.run q146)) (q94 q146) :); (Transfer.doneBase q99 _
        (Transfer.finish _ _ q145 q147) :) :); (Transfer.dischargeProof _ _ _ (id (opack_apply q35 q36)) _ q92 q149 :) :); (Transfer.dischargeProof _ _ _ (id (Eq.symm (opack_apply q35 q36))) _
        (Transfer.tr_eq _ _ q61 q62 _ _ q59 q60) q151 :) :); (Transfer.discharge _ _ (Extend (ieval qi1)) _ _ q31 q153 :) :); (Transfer.discharge _ _ q13 _ _ q9 q155 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q156 :)
      exact Transfer.doneClose _ _ q158); rename_i qc0; clear I qc0 p; intro I _ p capture capture); rfl

theorem boxed_slot (h : IsInternal D) : Boxed h.slot := by
  obtain ⟨_,rfl⟩ := h
  unfold Boxed
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q5 := GermKit.U.standard (Type v)
   let q11 := Arr I q5
   let q13 := Extend (ieval qi1)
   have q14 := @Exists.intro (Obj.El q11) (fun g => ieval qi1 = ieval g) qi1 rfl
   have q15 := fun (q12 : Obj.El q13) => id (opack_apply q14 (index q12))
   let q30 := Arr I (fixed (Type v))
   let q31 := opack (ieval qi1)
   let q38 := opack (ieval qi1)
   let q88 := Arr.{max u v, v + 1} q13 Dyn.{v}
   have q175 := fun (q1 : ShelfModel.Stage) => have q173 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :);
     have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q172 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Type v) (q10 : Rep q8.stage qi1 q9) =>
     have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q17 := (@Transfer.tr_std q8.stage (Type (v + 1))
     (Type v) :); have q28 := (fun (q18 : Obj.El I) (q19 : Reidx q8.stage) (q20 : (i : ShelfModel.Sample) → q2 (q8.run (q19.run i))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u)
     (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q8) q19) :); have q23 := (@Transfer.tr_std q19.stage (Type (v + 1)) (Type v) :);
     have q24 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q22 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9
     (q19.run i)) q24 (Rep.reidx q10 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q18 _ q20 q25 q21 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q18) _ q26 :) :); have q29 := (opack_rep _ _
     (ieval qi1) _ _ _ (Rep.reidx q3 q8) q17 q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q30 _ q31 _ (fun i x => q9 i x) q16 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q32 :);
     have q63 := (fun (q34 : Obj.El q13) (q35 : Reidx q8.stage) (q36 : (i : ShelfModel.Sample) → (x : q2 (q8.run (q35.run i))) × q9 (q35.run i) x) (q37 : Rep q35.stage q34 q36) => have q39 := (@Transfer.tr_std q35.stage (Type (v + 1))
     (Type v) :); have q50 := (fun (q40 : Obj.El I) (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → q2 (q8.run (q35.run (q41.run i)))) (q43 : Rep q41.stage q40 q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u)
     (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q35.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q35) q41) :); have q45 := (@Transfer.tr_std q41.stage (Type (v + 1))
     (Type v) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q44 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _
     (fun i => q9 (q35.run (q41.run i))) q46 (Rep.reidx (Rep.reidx q10 q35) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q40 _ q42 q47 q43 :); (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I q5 qi1 q40) _ q48 :) :); have q51 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q9 (q35.run i) x) (Rep.reidx (Rep.reidx q3 q8) q35) q39 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u)
     (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q8) q35) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard
     (Type (v + 1))) _ q5 _ (fun i => Type v) q52 q39 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q38 _ (fun i x => q9 (q35.run i) x) q53 q51 :); have q55 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q9
     (q35.run i) x) (Rep.reidx (Rep.reidx q3 q8) q35) q39 q50 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q30 _ q31 _ (fun i x => q9 (q35.run i) x) q52 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
     Sigma ρ.2) (ISigma q31) _ q34 _ q36 q56 q37 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q31 q34) _ q57 :); have q59 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type
     (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard
     (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q5) q38) (index q34) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q35.run i))⟩, Type v⟩, fun x => q9 (q35.run i) x⟩) (fun i =>
     (q36 i).fst) q54 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 q38 (index q34)) _ q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 (index q34)) _
     (@Transfer.Prog.models_push _ _ _ I _ _ _ _ (@Transfer.Prog.models_push _ _ _ q11 _ qi1 _ _ q53 (Rep.reidx q10 q35)) q58) :); (Transfer.tr_eq _ _ (ieval q38 (index q34)) (ieval qi1 (index q34)) _ _ q60 q61 :) :);
     have q64 := (@Transfer.tr_all q8.stage q13 (fun i => (x : q2 (q8.run i)) × q9 i x) (fun i => ieval q38 (index i) = ieval qi1 (index i)) (fun i i_1 => q9 i i_1.fst = q9 i i_1.fst) q33 q63 :); have q171 := (fun (q65 : Reidx q8.stage)
     (q66 : ∀ (i : ShelfModel.Sample) (i_1 : (x : q2 (q8.run (q65.run i))) × q9 (q65.run i) x), q9 (q65.run i) i_1.fst = q9 (q65.run i) i_1.fst) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
     (Type u)) _ I _ (fun i => q2 (q8.run (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q3 q8) q65) :); have q68 := (@Transfer.tr_std q65.stage (Type (v + 1)) (Type v) :); have q79 := (fun (q69 : Obj.El I)
     (q70 : Reidx q65.stage) (q71 : (i : ShelfModel.Sample) → q2 (q8.run (q65.run (q70.run i)))) (q72 : Rep q70.stage q69 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
     (q8.run (q65.run (q70.run i)))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q65) q70) :); have q74 := (@Transfer.tr_std q70.stage (Type (v + 1)) (Type v) :); have q75 := (Transfer.Prog.models_push _
     (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q73 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q65.run (q70.run i))) q75 (Rep.reidx
     (Rep.reidx q10 q65) q70) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q69 _ q71 q76 q72 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q69) _ q77 :) :); have q80 := (opack_rep _ _ (ieval qi1) _ _
     (fun i x => q9 (q65.run i) x) (Rep.reidx (Rep.reidx q3 q8) q65) q68 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q30 _ q31 _ (fun i x => q9 (q65.run i) x) q67 q80 :);
     have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q13 _ (fun i => (x : q2 (q8.run (q65.run i))) × q9
     (q65.run i) x) (@Transfer.Prog.models_empty q65.stage) q82 :); have q84 := (@Transfer.tr_std q65.stage (Type (v + 1)) GermKit.D :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
     (v + 1))) _ Dyn _ (fun i => GermKit.D) q83 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q165 := (fun (q87 : Obj.El q88) (q89 : Reidx q65.stage)
     (q90 : (i : ShelfModel.Sample) → (@Sigma.{u, v} (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q65 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q65) q89 i)))) fun (x : q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q65
     (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q65) q89 i)))) => q9 (@Reidx.run (@Reidx.stage q1 q8) q65 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q65) q89 i)) x) → GermKit.D.{v}) (q91 : Rep q89.stage q87 q90) =>
     have q92 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q65.run (q89.run i)))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q65) q89) :);
     have q93 := (@Transfer.tr_std q89.stage (Type (v + 1)) (Type v) :); have q106 := (fun (q94 : Obj.El I) (q95 : Reidx q89.stage) (q96 : (i : ShelfModel.Sample) → q2 (q8.run (q65.run (q89.run (q95.run i)))))
     (q97 : Rep q95.stage q94 q96) => have q98 := (@Transfer.tr_std q95.stage (Type (v + 1)) (Type v) :); have q99 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q65) q89) q95 :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q65.run (q89.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard
     (Type (v + 1))) _ q5 _ (fun i => Type v) q100 q98 :); have q102 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q65) q89) q95 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q65.run (q89.run
     (q95.run i)))) q101 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q103 q97 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q94) _ q104 :) :); have q107 := (opack_rep _ _
     (ieval qi1) _ _ (fun i x => q9 (q65.run (q89.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q65) q89) q93 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q30 _ q31 _ (fun i x => q9 (q65.run
     (q89.run i)) x) q92 q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q108 :); have q163 := (fun (q110 : Obj.El q13) (q111 : Reidx q89.stage) (q112 : (i : ShelfModel.Sample) → (x : q2 (q8.run (q65.run
     (q89.run (q111.run i))))) × q9 (q65.run (q89.run (q111.run i))) x) (q113 : Rep q111.stage q110 q112) => let q114 := (index q110 :); let q115 := (ieval qi1 q114 :); let q116 := (slot q14 q110 :);
     have q117 := (@Transfer.tr_std q111.stage (Type (v + 1)) (Type v) :); have q118 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q65) q89) q111 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
     (Type u)) _ I _ (fun i => q2 (q8.run (q65.run (q89.run (q111.run i))))) (@Transfer.Prog.models_empty q111.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _
     (fun i => Type v) q119 q117 :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q65) q89) q111 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q65.run (q89.run
     (q111.run i)))) q120 q121 :); have q133 := (fun (q123 : Obj.El I) (q124 : Reidx q111.stage) (q125 : (i : ShelfModel.Sample) → q2 (q8.run (q65.run (q89.run (q111.run (q124.run i)))))) (q126 : Rep q124.stage q123 q125) =>
     have q127 := (@Transfer.tr_std q124.stage (Type (v + 1)) (Type v) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q8.run (q65.run (q89.run (q111.run (q124.run i))))))
     (@Transfer.Prog.models_empty q124.stage) (@Rep.reidx _ _ _ I _ q118 q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q5 _ (fun i => Type v) q128 q127 :);
     have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ qi1 _ (fun i => q9 (q65.run (q89.run (q111.run (q124.run i))))) q129 (Rep.reidx q121 q124) :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) I _ q123 _ q125 q130 q126 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q123) _ q131 :) :); have q134 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q9 (q65.run (q89.run (q111.run i))) x) q118 q117 q133 :);
     have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q30 _ q31 _ (fun i x => q9 (q65.run (q89.run (q111.run i))) x) q119 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2)
     (ISigma q31) _ q110 _ q112 q135 q113 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q31 q110) _ q136 :); have q138 := (@Transfer.Prog.models_push q111.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type
     (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard
     (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q5) qi1) q114 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q65.run (q89.run (q111.run i))))⟩, Type v⟩, q9 (q65.run (q89.run
     (q111.run i)))⟩) (fun i => (q112 i).fst) q122 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 qi1 q114) _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q115 _ (fun i => q9
     (q65.run (q89.run (q111.run i))) (q112 i).fst) (@Transfer.Prog.models_empty q111.stage) q139 :); have q141 := (itransport._proof_2 _ _ (opack_apply q14 q114) (ISigma.snd q110) :); have q143 := (fun (q142 : ShelfModel.Sample) => q66
     (q89.run (q111.run q142)) (q112 q142) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ q38 _ (fun i x => q9 (q65.run (q89.run (q111.run i))) x) q120 (@opack_rep _ I q5 _ _ _ _ q118 q117 q133) :);
     have q145 := (@Transfer.Prog.models_push q111.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ =>
     ρ.1.2 → ρ.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
     (Type u)) Transfer.Prog.empty I) q5) q38) q114 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q65.run (q89.run (q111.run i))))⟩, Type v⟩, fun x => q9 (q65.run (q89.run (q111.run i))) x⟩) (fun i => (q112 i).fst) q144 q137 :);
     have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 q38 q114) _ q145 :); let q147 := (ieval q38 q114 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q147 _ (fun i => q9 (q65.run (q89.run
     (q111.run i))) (q112 i).fst) (@Transfer.Prog.models_empty q111.stage) q146 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type v) q5 _ q115 _ (fun i => q9 (q65.run (q89.run (q111.run i))) (q112 i).fst) q148 q139 :);
     have q150 := (@Transfer.Prog.models_assumeProof q111.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q147 = q115) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q147) q115) (opack_apply q14 q114) (fun i => ⟨⟨PUnit.unit, q9 (q65.run (q89.run (q111.run i))) (q112 i).fst⟩, q9 (q65.run (q89.run (q111.run i)))
     (q112 i).fst⟩) q143 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.snd._proof_1 I q31 q110) _ q136 :); have q152 := (opack_apply q14 q114 :); have q153 := (@Transfer.Prog.models_push q111.stage
     ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q147 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q147 = q115) (Transfer.Prog.push
     ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q147) q115) q152) (ISigma.snd q110) (fun i => ⟨⟨⟨PUnit.unit, q9 (q65.run (q89.run (q111.run i))) (q112 i).fst⟩, q9
     (q65.run (q89.run (q111.run i))) (q112 i).fst⟩, q66 (q89.run (q111.run i)) (q112 i)⟩) (fun i => (q112 i).snd) q150 q151 :); have q154 := (@Transfer.Prog.models_push q111.stage ((_ : PUnit.{1}) × Type v) (fun ρ => ρ.2) q115
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q5 Transfer.Prog.empty q115) q116 (fun i => ⟨PUnit.unit, q9 (q65.run (q89.run (q111.run i))) (q112 i).fst⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q65.run (q89.run
     (q111.run i))) (q112 i).fst⟩, q9 (q65.run (q89.run (q111.run i))) (q112 i).fst⟩, q66 (q89.run (q111.run i)) (q112 i)⟩, (q112 i).snd⟩) (q112 i).snd) q140 (Transfer.Prog.rep_read _ _ _ _ _ q141 _ q153) :);
     have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q115 q116) _ q154 :); have q156 := (@Transfer.tr_std q111.stage (Type (v + 1)) GermKit.D :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v))
     (GermKit.U.standard (Type (max u v))) _ q13 _ (fun i => (x : q2 (q8.run (q65.run (q89.run (q111.run i))))) × q9 (q65.run (q89.run (q111.run i))) x) (@Transfer.Prog.models_empty q111.stage)
     (@Transfer.Prog.rep_readType _ _ _ _ _ q135) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q157 q156 :); have q159 := (Transfer.Prog.models_push _
     (fun ρ => ρ.1.2 → ρ.2) q88 _ q87 _ (fun i => q90 (q111.run i)) q158 (Rep.reidx q91 q111) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ q110 _ q112 q159 q113 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 q13 Dyn q87 q110) _ q160 :); (Transfer.tr_eq _ _ (ibox q116) (ieval q87 q110) _ _ q155 q161 :) :); (@Transfer.tr_all q89.stage q13 (fun i => (x : q2 (q8.run (q65.run (q89.run i)))) × q9 (q65.run (q89.run i)) x)
     (fun i => ibox (slot q14 i) = ieval q87 i) (fun i i_1 => { type := q9 (q65.run (q89.run i)) i_1.fst, val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q65.run (q89.run i)) i_1.fst⟩, q9 (q65.run (q89.run i)) i_1.fst⟩, q66
                                                                  (q89.run i) i_1⟩, i_1.snd⟩) i_1.snd } = q90 i i_1) q109 q163 :) :); have q166 := (@Transfer.tr_ex q65.stage q88 (fun (i : ShelfModel.Sample) => (@Sigma.{u, v} (q2
     (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q65 i))) fun (x : q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q65 i))) => q9 (@Reidx.run (@Reidx.stage q1 q8) q65 i) x) → GermKit.D.{v}) (fun g => ∀ (i : Obj.El q13), ibox
     (slot q14 i) = ieval g i) (fun i g => ∀ (i_1 : (x : q2 (q8.run (q65.run i))) × q9
     (q65.run i) x), { type := q9 (q65.run i) i_1.fst, val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q65.run i) i_1.fst⟩, q9 (q65.run i) i_1.fst⟩, q66 i i_1⟩, i_1.snd⟩) i_1.snd } = g i_1) q86 q165 :); have q169 := (fun
     (q167 : ShelfModel.Sample) => @AutoInt.solve ((x : q2 (q8.run (q65.run q167))) × q9 (q65.run q167) x) GermKit.D (fun i =>
     { type := q9 (q65.run q167) i.fst, val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q9 (q65.run q167) i.fst⟩, q9 (q65.run q167) i.fst⟩, q66 q167 i⟩, i.snd⟩) i.snd }) :); (Transfer.doneBase q65.stage _
     (Transfer.finish _ _ q166 q169) :) :); (Transfer.dischargeProof _ _ _ q15 _ q64 q171 :) :); (Transfer.discharge _ _ q11 _ _ q7 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q173 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q175))

theorem index_internal (h : IsInternal D) : IsInternal (index (D := D)) := by
  obtain ⟨_,rfl⟩ := h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q4 := GermKit.U.standard (Type u)
   let q6 := GermKit.U.standard (Type v)
   let q12 := Arr I q6
   let q27 := opack (ieval qi1)
   let q30 := Extend (ieval qi1)
   let q35 := Arr q30 I
   have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
     have q7 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
     ρ.1.2 → ρ.2) _ _ q7 :); have q92 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Type v) (q11 : Rep q9.stage qi1 q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2
     (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (@Transfer.tr_std q9.stage (Type (v + 1)) (Type v) :); have q25 := (fun (q15 : Obj.El I) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2
     (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :);
     have q20 := (@Transfer.tr_std q16.stage (Type (v + 1)) (Type v) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q19 q20 :);
     have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ qi1 _ (fun i => q10 (q16.run i)) q21 (Rep.reidx q11 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q15 _ q17 q22 q18 :);
     (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 qi1 q15) _ q23 :) :); have q26 := (opack_rep _ _ (ieval qi1) _ _ _ (Rep.reidx q3 q9) q14 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed
     (Type v))) _ q27 _ (fun i x => q10 i x) q13 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
     (max u v))) _ q30 _ (fun i => (x : q2 (q9.run i)) × q10 i x) (@Transfer.Prog.models_empty q9.stage) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run i)) q31 (Rep.reidx q3 q9) :);
     have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q86 := (fun (q34 : Obj.El q35) (q36 : Reidx q9.stage) (q37 : (i : ShelfModel.Sample) → (x : q2 (q9.run (q36.run i))) × q10 (q36.run i) x → q2 (q9.run
     (q36.run i))) (q38 : Rep q36.stage q34 q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q3 q9) q36) :);
     have q40 := (@Transfer.tr_std q36.stage (Type (v + 1)) (Type v) :); have q51 := (fun (q41 : Obj.El I) (q42 : Reidx q36.stage) (q43 : (i : ShelfModel.Sample) → q2 (q9.run (q36.run (q42.run i)))) (q44 : Rep q42.stage q41 q43) =>
     have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q36.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q36) q42) :);
     have q46 := (@Transfer.tr_std q42.stage (Type (v + 1)) (Type v) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q45 q46 :);
     have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ qi1 _ (fun i => q10 (q36.run (q42.run i))) q47 (Rep.reidx (Rep.reidx q11 q36) q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) I _ q41 _ q43 q48 q44 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 qi1 q41) _ q49 :) :); have q52 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q10 (q36.run i) x) (Rep.reidx (Rep.reidx q3 q9) q36) q40 q51 :);
     have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ q27 _ (fun i x => q10 (q36.run i) x) q39 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q53 :); have q84 := (fun
     (q55 : Obj.El q30) (q56 : Reidx q36.stage) (q57 : (i : ShelfModel.Sample) → (x : q2 (q9.run (q36.run (q56.run i)))) × q10 (q36.run (q56.run i)) x) (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u) q4 _ I _ (fun i => q2 (q9.run (q36.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q36) q56) :); have q60 := (@Transfer.tr_std q56.stage (Type (v + 1)) (Type v) :);
     have q73 := (fun (q61 : Obj.El I) (q62 : Reidx q56.stage) (q63 : (i : ShelfModel.Sample) → q2 (q9.run (q36.run (q56.run (q62.run i))))) (q64 : Rep q62.stage q61 q63) => have q65 := (@Transfer.tr_std q62.stage (Type (v + 1))
     (Type v) :); have q66 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q36) q56) q62 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q36.run (q56.run (q62.run i)))))
     (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q67 q65 :); have q69 := (Rep.reidx (Rep.reidx
     (Rep.reidx q11 q36) q56) q62 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ qi1 _ (fun i => q10 (q36.run (q56.run (q62.run i)))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) I _ q61 _ q63 q70 q64 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 qi1 q61) _ q71 :) :); have q74 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q10 (q36.run (q56.run i)) x) (Rep.reidx (Rep.reidx
     (Rep.reidx q3 q9) q36) q56) q60 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ q27 _ (fun i x => q10 (q36.run (q56.run i)) x) q59 q74 :); have q76 := (Transfer.Prog.models_push _
     (fun ρ => Sigma ρ.2) (ISigma q27) _ q55 _ q57 q75 q58 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.fst._proof_1 I q27 q55) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard
     (Type (max u v))) _ q30 _ (fun i => (x : q2 (q9.run (q36.run (q56.run i)))) × q10 (q36.run (q56.run i)) x) (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q79 := (Transfer.Prog.models_push _
     (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q36.run (q56.run i)))) q78 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q36) q56) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q35 _ q34 _ (fun i => q37
     (q56.run i)) q79 (Rep.reidx q38 q56) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q30 _ q55 _ q57 q80 q58 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q30 I q34 q55) _ q81 :);
     (Transfer.tr_eq _ _ (index q55) (ieval q34 q55) _ _ q77 q82 :) :); (@Transfer.tr_all q36.stage q30 (fun i => (x : q2 (q9.run (q36.run i))) × q10 (q36.run i) x) (fun i => index i = ieval q34 i) (fun i i_1 =>
     i_1.fst = q37 i i_1) q54 q84 :) :); have q87 := (@Transfer.tr_ex q9.stage q35 (fun i => (x : q2 (q9.run i)) × q10 i x → q2 (q9.run i)) (fun g => ∀ (i : Obj.El q30), index i = ieval g i) (fun i g => ∀ (i_1 : (x : q2
     (q9.run i)) × q10 i x), i_1.fst = g i_1) q33 q86 :); have q90 := (fun (q88 : ShelfModel.Sample) => @AutoInt.solve ((x : q2 (q9.run q88)) × q10 q88 x) (q2 (q9.run q88)) Sigma.fst :); (Transfer.doneBase q9.stage _
     (Transfer.finish _ _ q87 q90) :) :); (Transfer.discharge _ _ q12 _ _ q8 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q93 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q95))

set_option maxHeartbeats 4000000 in
theorem pair_internal (h : IsInternal D) {J : Obj} {f : J → I} (hf : IsInternal f)
    {k : ∀ j, D (f j)} (hk : Boxed k) :
    IsInternal (fun j => h.pair (f j) (k j)) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := hf
  obtain ⟨_,_,rfl⟩ := hk.sections
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q6 := GermKit.U.standard (Type u)
   let q8 := GermKit.U.standard (Type v)
   let q14 := Arr I q8
   let q21 := Arr J I
   have q23 := @Exists.intro (Obj.El q14) (fun g => ieval qi1 = ieval g) qi1 rfl
   have q24 := fun (q22 : Obj.El J) => id (Eq.symm (opack_apply q23 (ieval qi2 q22)))
   let q41 := opack (ieval qi1)
   let q70 := opack fun i => ieval qi1 (ieval qi2 i)
   let q133 := opack fun i => ieval qi1 (ieval qi2 i)
   let q156 := Extend (ieval qi1)
   have q275 := fun (q1 : ShelfModel.Stage) => have q273 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 J q2) => have q271 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _
     (fun ρ => Type u) q6 _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q7 (@Transfer.tr_std q1 (Type (v + 1))
     (Type v)) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q270 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q4 (q11.run i) → Type v) (q13 : Rep q11.stage qi1 q12) =>
     have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.models_push _
     (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run i)) q15 (Rep.reidx q5 q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q269 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q2
     (q11.run (q18.run i)) → q4 (q11.run (q18.run i))) (q20 : Rep q18.stage qi2 q19) => have q61 := (fun (q25 : Obj.El J) (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q26.run i))))
     (q28 : Rep q26.stage q25 q27) => let q29 := (ieval qi2 q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
     (Rep.reidx (Rep.reidx q5 q11) q18) q26) :); have q31 := (@Transfer.tr_std q26.stage (Type (v + 1)) (Type v) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i =>
     Type v) q30 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q26.run i))) q32 (Rep.reidx (Rep.reidx q13 q18) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q26) :); have q35 := (Transfer.Prog.models_push _
     (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q26.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ qi2 _ (fun i => q19
     (q26.run i)) q35 (Rep.reidx q20 q26) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q25 _ q27 q36 q28 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qi2 q25) _ q37 :);
     have q39 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q14
     (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q8) qi1) q29 (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run
     (q18.run (q26.run i)))⟩, Type v⟩, q12 (q18.run (q26.run i))⟩) (fun i => q19 (q26.run i) (q27 i)) q33 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q29) _ q39 :); have q54 := (fun (q42 : Obj.El I)
     (q43 : Reidx q26.stage) (q44 : (i : ShelfModel.Sample) → q4 (q11.run (q18.run (q26.run (q43.run i))))) (q45 : Rep q43.stage q42 q44) => have q46 := (@Transfer.tr_std q43.stage (Type (v + 1)) (Type v) :); have q47 := (Rep.reidx
     (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q26) q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q26.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q47 :);
     have q49 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q48 q46 :); have q50 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q18) q26) q43 :);
     have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q26.run (q43.run i)))) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q42 _ q44 q51 q45 :);
     (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q42) _ q52 :) :); have q55 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q12 (q18.run (q26.run i)) x) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q26) q31 q54 :);
     have q56 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q30 q31 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed
     (Type v))) _ q41 _ (fun i x => q12 (q18.run (q26.run i)) x) q56 q55 :); have q58 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
     ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1)))
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) (fixed (Type v))) q41) q29 (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q26.run i)))⟩, Type v⟩, fun x => q12 (q18.run (q26.run i)) x⟩) (fun i => q19
     (q26.run i) (q27 i)) q57 q38 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q41 q29) _ q58 :); (Transfer.tr_eq _ _ (ieval qi1 q29) (ieval q41 q29) _ _ q40 q59 :) :);
     have q62 := (Transfer.tr_all _ _ (fun i => ieval qi1 (ieval qi2 i) = ieval q41 (ieval qi2 i)) (fun i i_1 => q12 (q18.run i) (q19 i i_1) = q12 (q18.run i) (q19 i i_1)) (Rep.reidx (Rep.reidx q3 q11) q18) q61 :); have q268 := (fun
     (q63 : Reidx q18.stage) (q64 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q11.run (q18.run (q63.run i)))), q12 (q18.run (q63.run i)) (q19 (q63.run i) i_1) = q12 (q18.run (q63.run i)) (q19 (q63.run i) i_1)) => have q108 := (fun
     (q66 : Obj.El J) (q67 : Reidx q63.stage) (q68 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q63.run (q67.run i))))) (q69 : Rep q67.stage q66 q68) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q63) q67 :);
     have q72 := (@Transfer.tr_std q67.stage (Type (v + 1)) (Type v) :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q63) q67 :); have q89 := (fun (q73 : Obj.El J) (q74 : Reidx q67.stage)
     (q75 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q63.run (q67.run (q74.run i)))))) (q76 : Rep q74.stage q73 q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run
     (q67.run (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (Rep.reidx (Rep.reidx q5 q11) q18) q63) q67) q74) :); have q78 := (@Transfer.tr_std q74.stage (Type
     (v + 1)) (Type v) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _
     (fun i => q12 (q18.run (q63.run (q67.run (q74.run i))))) q79 (@Rep.reidx _ q14 _ qi1 _ (@Rep.reidx _ q14 _ qi1 _ (@Rep.reidx _ q14 _ qi1 _ (Rep.reidx q13 q18) q63) q67) q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run (q63.run (q67.run (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ _ _ J _ q71 q74) :); have q83 := (Transfer.Prog.models_push _
     (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q67.run (q74.run i)))))) q81 (Rep.reidx q82 q74) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ qi2 _ (fun i => q19 (q63.run (q67.run
     (q74.run i)))) q83 (@Rep.reidx _ q21 _ qi2 _ (@Rep.reidx _ q21 _ qi2 _ (@Rep.reidx _ q21 _ qi2 q19 q20 q63) q67) q74) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q73 _ q75 q84 q76 :);
     have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qi2 q73) _ q85 :); have q87 := (@Transfer.Prog.models_push q74.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I
     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1)))
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q8) qi1) (ieval qi2 q73) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q67.run (q74.run i)))))⟩, Type v⟩, q12 (q18.run (q63.run (q67.run
     (q74.run i))))⟩) (fun i => q19 (q63.run (q67.run (q74.run i))) (q75 i)) q80 q86 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 (ieval qi2 q73)) _ q87 :) :); have q90 := (opack_rep _ _ (fun i => ieval qi1
     (ieval qi2 i)) _ _ (fun i i_1 => q12 (q18.run (q63.run (q67.run i))) (q19 (q63.run (q67.run i)) i_1)) q71 q72 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2
     (q11.run (q18.run (q63.run (q67.run i))))) (@Transfer.Prog.models_empty q67.stage) q71 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q91 q72 :);
     have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q8) _ q70 _ (fun i i_1 => q12 (q18.run (q63.run (q67.run i))) (q19 (q63.run (q67.run i)) i_1)) q92 q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) J _ q66 _ q68 q93 q69 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q8 q70 q66) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run
     (q67.run i))))) q91 q82 :); have q97 := (Rep.reidx (@Rep.reidx _ q21 _ qi2 q19 q20 q63) q67 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ qi2 _ (fun i => q19 (q63.run (q67.run i))) q96 q97 :);
     have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q66 _ q68 q98 q69 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qi2 q66) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
     Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q67.run i))))) (@Transfer.Prog.models_empty q67.stage) q82 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _
     (fun i => Type v) q101 q72 :); have q103 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q18) q63) q67 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q63.run
     (q67.run i)))) q102 q103 :); have q105 := (@Transfer.Prog.models_push q67.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type
     (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q8) qi1)
     (ieval qi2 q66) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q67.run i))))⟩, Type v⟩, q12 (q18.run (q63.run (q67.run i)))⟩) (fun i => q19 (q63.run (q67.run i)) (q68 i)) q104 q100 :);
     have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 (ieval qi2 q66)) _ q105 :); (Transfer.tr_eq _ _ (ieval q70 q66) (ieval qi1 (ieval qi2 q66)) _ _ q95 q106 :) :); have q109 := (@Transfer.tr_all q63.stage J
     (fun i => q2 (q11.run (q18.run (q63.run i)))) (fun i => ieval q70 i = ieval qi1 (ieval qi2 i)) (fun i i_1 => q12 (q18.run (q63.run i)) (q19 (q63.run i) i_1) = q12 (q18.run (q63.run i)) (q19 (q63.run i) i_1)) (Rep.reidx (Rep.reidx
     (Rep.reidx q3 q11) q18) q63) q108 :); have q266 := (fun (q110 : Reidx q63.stage) (q111 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q11.run (q18.run (q63.run (q110.run i))))), q12 (q18.run (q63.run (q110.run i))) (q19 (q63.run
     (q110.run i)) i_1) = q12 (q18.run (q63.run (q110.run i))) (q19 (q63.run (q110.run i)) i_1)) => have q112 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q63) q110 :); have q113 := (@Transfer.tr_std q110.stage (Type (v + 1))
     (Type v) :); have q123 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q63) q110 :); have q131 := (fun (q114 : Obj.El J) (q115 : Reidx q110.stage) (q116 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q63.run (q110.run
     (q115.run i)))))) (q117 : Rep q115.stage q114 q116) => have q118 := (@Transfer.tr_std q115.stage (Type (v + 1)) (Type v) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run
     (q110.run (q115.run i)))))) (@Transfer.Prog.models_empty q115.stage) (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q63) q110) q115) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
     Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q119 q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q63.run (q110.run (q115.run i))))) q120
     (@Rep.reidx _ q14 _ qi1 _ (@Rep.reidx _ q14 _ qi1 _ (Rep.reidx (Rep.reidx q13 q18) q63) q110) q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run
     (q63.run (q110.run (q115.run i)))))) (@Transfer.Prog.models_empty q115.stage) (@Rep.reidx _ _ _ J _ q112 q115) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run
     (q115.run i)))))) q122 (Rep.reidx q123 q115) :); have q125 := (Rep.reidx (@Rep.reidx _ q21 _ qi2 _ (@Rep.reidx _ q21 _ qi2 q19 q20 q63) q110) q115 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ qi2 _
     (fun i => q19 (q63.run (q110.run (q115.run i)))) q124 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q114 _ q116 q126 q117 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 J I qi2 q114) _ q127 :); have q129 := (@Transfer.Prog.models_push q115.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
     ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ =>
     Type u) q6 Transfer.Prog.empty I) q8) qi1) (ieval qi2 q114) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q110.run (q115.run i)))))⟩, Type v⟩, q12 (q18.run (q63.run (q110.run (q115.run i))))⟩) (fun i => q19 (q63.run (q110.run
     (q115.run i))) (q116 i)) q121 q128 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 (ieval qi2 q114)) _ q129 :) :); have q132 := (opack_rep _ _ (fun i => ieval qi1 (ieval qi2 i)) _ _ (fun i i_1 => q12 (q18.run (q63.run
     (q110.run i))) (q19 (q63.run (q110.run i)) i_1)) q112 q113 q131 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run (q63.run (q110.run i)))))
     (@Transfer.Prog.models_empty q110.stage) q112 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr J (fixed (Type v))) _ q133 _ (fun i i_1 => q12 (q18.run (q63.run (q110.run i))) (q19 (q63.run
     (q110.run i)) i_1)) q134 q132 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q135 :); have q264 := (fun (q137 : Reidx q110.stage) (q138 : (i : ShelfModel.Sample) → (x : q2 (q11.run (q18.run (q63.run
     (q110.run (q137.run i)))))) → q12 (q18.run (q63.run (q110.run (q137.run i)))) (q19 (q63.run (q110.run (q137.run i))) x)) (q139 : Rep q137.stage qi3 q138) => have q140 := (@Transfer.tr_std q137.stage (Type (v + 1)) (Type v) :);
     have q151 := (fun (q141 : Obj.El I) (q142 : Reidx q137.stage) (q143 : (i : ShelfModel.Sample) → q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q142.run i))))))) (q144 : Rep q142.stage q141 q143) =>
     have q145 := (@Transfer.tr_std q142.stage (Type (v + 1)) (Type v) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q142.run i)))))))
     (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ q123 q137) q142) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i =>
     Type v) q146 q145 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q142.run i)))))) q147 (@Rep.reidx _ q14 _ qi1 _ (@Rep.reidx _ q14 _ qi1 _
     (@Rep.reidx _ q14 _ qi1 _ (Rep.reidx (Rep.reidx q13 q18) q63) q110) q137) q142) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q141 _ q143 q148 q144 :); (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I q8 qi1 q141) _ q149 :) :); have q152 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q12 (q18.run (q63.run (q110.run (q137.run i)))) x) (@Rep.reidx _ q6 _ I _ q123 q137) q140 q151 :);
     have q153 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run (q137.run i)))))) (@Transfer.Prog.models_empty q137.stage) (@Rep.reidx _ q6 _ I _ q123 q137) :);
     have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ q41 _ (fun i x => q12 (q18.run (q63.run (q110.run (q137.run i)))) x) q153 q152 :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ =>
     Sigma ρ.2) _ _ q154 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run (q63.run (q110.run (q137.run i)))))) (@Transfer.Prog.models_empty q137.stage)
     (@Rep.reidx _ _ _ J _ q112 q137) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q156 _ (fun i => (x : q4 (q11.run (q18.run (q63.run (q110.run (q137.run i)))))) × q12
     (q18.run (q63.run (q110.run (q137.run i)))) x) q157 q155 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q158 :); have q258 := (fun (q160 : Obj.El (Arr J q156)) (q161 : Reidx q137.stage)
     (q162 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run i)))))) → (x : q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run i))))))) × q12 (q18.run (q63.run (q110.run (q137.run
     (q161.run i))))) x) (q163 : Rep q161.stage q160 q162) => have q193 := (Rep.reidx (@Rep.reidx _ q21 _ qi2 _ (@Rep.reidx _ q21 _ qi2 _ (@Rep.reidx _ q21 _ qi2 q19 q20 q63) q110) q137) q161 :); have q256 := (fun (q164 : Obj.El J)
     (q165 : Reidx q161.stage) (q166 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))) (q167 : Rep q165.stage q164 q166) => let q168 := (ieval qi2 q164 :);
     let q169 := (ieval qi1 q168 :); let q170 := (ieval q41 q168 :); have q171 := (Eq.symm (opack_apply q23 q168) :); let q172 := (sec qi4 qi3 q164 :); let q173 := (itransport q169 q170 q171 q172 :);
     have q174 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))) (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ q6 _ I _
     (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ q123 q137) q161) q165) :); have q175 := (@Transfer.tr_std q165.stage (Type (v + 1)) (Type v) :); have q184 := (Rep.reidx (@Rep.reidx _ q14 _ qi1 _ (@Rep.reidx _ q14 _ qi1 _
     (@Rep.reidx _ q14 _ qi1 _ (Rep.reidx (Rep.reidx q13 q18) q63) q110) q137) q161) q165 :); have q188 := (fun (q176 : Obj.El I) (q177 : Reidx q165.stage) (q178 : (i : ShelfModel.Sample) → q4 (q11.run (q18.run (q63.run (q110.run (q137.run
     (q161.run (q165.run (q177.run i))))))))) (q179 : Rep q177.stage q176 q178) => have q180 := (Rep.reidx (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ q123 q137) q161) q165) q177 :);
     have q181 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run (q177.run i))))))))) (@Transfer.Prog.models_empty q177.stage) q180 :);
     have q182 := (@Transfer.tr_std q177.stage (Type (v + 1)) (Type v) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q181 q182 :);
     have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run (q177.run i)))))))) q183 (Rep.reidx q184 q177) :);
     have q186 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q176 _ q178 q185 q179 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 q176) _ q186 :) :); have q189 := (opack_rep _ _ (ieval qi1) _ _ (fun i x => q12
     (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) x) (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ q123 q137) q161) q165) q175 q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.2 → Type v) (Arr I (fixed (Type v))) _ q41 _ (fun i x => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) x) q174 q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
     (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))) (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _
     (@Rep.reidx _ _ _ J _ q112 q137) q161) q165) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))) q191 (@Rep.reidx _ q6 _ I _
     (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ q123 q137) q161) q165) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ qi2 _ (fun i => q19 (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) q192
     (Rep.reidx q193 q165) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q164 _ q166 q194 q167 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qi2 q164) _ q195 :);
     have q197 := (@Transfer.Prog.models_push q165.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v)))
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q41) q168 (fun i => ⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))⟩, fun x => q12 (q18.run (q63.run (q110.run
     (q137.run (q161.run (q165.run i)))))) x⟩) (fun i => q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i)) q190 q196 :); have q200 := (fun (q198 : ShelfModel.Sample) => q64 (q110.run (q137.run (q161.run
     (q165.run q198)))) (q166 q198) :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q174 q175 :); have q202 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i))))))) q201 q184 :); have q203 := (@Transfer.Prog.models_push q165.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type
     (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard
     (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q8) qi1) q168 (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))⟩, Type v⟩, q12 (q18.run
     (q63.run (q110.run (q137.run (q161.run (q165.run i))))))⟩) (fun i => q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i)) q202 q196 :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _
     (@ieval._proof_1 I q8 qi1 q168) _ q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type v) q8 _ q169 _ (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run
     (q161.run (q165.run i))))) (q166 i))) (@Transfer.Prog.models_empty q165.stage) q204 :); have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) q41 q168) _ (@Transfer.Prog.models_push _ _ _ I _ q168 _ _
     (@Transfer.Prog.models_push _ _ _ _ _ q41 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q174 q175) q189) q196) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type v) q8 _ q170 _ (fun i => q12 (q18.run (q63.run (q110.run
     (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))) q205 q206 :); have q208 := (@Transfer.Prog.models_assumeProof q165.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ =>
     ρ.1.2 = ρ.2) (q169 = q170) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q8 Transfer.Prog.empty q169) q170) q171 (fun i => ⟨⟨PUnit.unit, q12 (q18.run (q63.run
     (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run
     (q165.run i))))) (q166 i))⟩) q200 q207 :); have q209 := (itransport._proof_2 _ _ (opack_apply qi4 q164) (deval qi3 q164) :); have q212 := (fun (q210 : ShelfModel.Sample) => q111 (q137.run (q161.run (q165.run q210))) (q166 q210) :);
     have q230 := (fun (q213 : Obj.El J) (q214 : Reidx q165.stage) (q215 : (i : ShelfModel.Sample) → q2 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run (q214.run i))))))))) (q216 : Rep q214.stage q213 q215) =>
     have q217 := (Rep.reidx (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ (@Rep.reidx _ q6 _ I _ q123 q137) q161) q165) q214 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run
     (q110.run (q137.run (q161.run (q165.run (q214.run i))))))))) (@Transfer.Prog.models_empty q214.stage) q217 :); have q219 := (@Transfer.tr_std q214.stage (Type (v + 1)) (Type v) :); have q220 := (Transfer.Prog.models_push _ (fun ρ =>
     Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q218 q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ qi1 _ (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q161.run
     (q165.run (q214.run i)))))))) q220 (@Rep.reidx _ q14 _ qi1 _ q184 q214) :); have q222 := (Rep.reidx (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q112 q137) q161) q165) q214 :);
     have q223 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run (q214.run i)))))))))
     (@Transfer.Prog.models_empty q214.stage) q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type u) q6 _ I _ (fun i => q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run (q214.run i))))))))) q223 q217 :);
     have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ qi2 _ (fun i => q19 (q63.run (q110.run (q137.run (q161.run (q165.run (q214.run i))))))) q224 (@Rep.reidx _ q21 _ qi2 _ (Rep.reidx q193 q165) q214) :);
     have q226 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q213 _ q215 q225 q216 :); have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I qi2 q213) _ q226 :); have q228 := (@Transfer.Prog.models_push q214.stage
     ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
     (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q8) qi1) (ieval qi2 q213) (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q110.run (q137.run
     (q161.run (q165.run (q214.run i))))))))⟩, Type v⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run (q214.run i)))))))⟩) (fun i => q19 (q63.run (q110.run (q137.run (q161.run (q165.run (q214.run i))))))
     (q215 i)) q221 q227 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 qi1 (ieval qi2 q213)) _ q228 :) :); have q231 := (opack_rep _ _ (fun i => ieval qi1 (ieval qi2 i)) _ _ (fun i i_1 => q12 (q18.run (q63.run (q110.run
     (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) i_1)) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q112 q137) q161) q165) q175 q230 :);
     have q232 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q8 _ (fun i => Type v) q191 q175 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q8) _ q70 _
     (fun i i_1 => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) i_1)) q232 q231 :); have q234 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.1.2) J _ q164 _ q166 q233 q167 :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q8 q70 q164) _ q234 :); let q236 := (ieval q70 q164 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type v) q8 _ q236 _
     (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))) (@Transfer.Prog.models_empty q165.stage) q235 :);
     have q238 := (Transfer.Prog.models_push _ (fun ρ => Type v) q8 _ q169 _ (fun i => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i)))))
     (q166 i))) q237 q204 :); have q239 := (@Transfer.Prog.models_assumeProof q165.stage ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q236 = q169) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q8
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q8 Transfer.Prog.empty q236) q169) (opack_apply qi4 q164) (fun i => ⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run
     (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩) q212 q238 :); have q240 := (opack_rep _ _ (fun i =>
     ieval qi1 (ieval qi2 i)) _ _ (fun i i_1 => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) i_1)) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _
     (@Rep.reidx _ _ _ J _ q112 q137) q161) q165) q175 q230 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr J (fixed (Type v))) _ q133 _ (fun i i_1 => q12 (q18.run (q63.run (q110.run (q137.run (q161.run
     (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) i_1)) q191 q240 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr q133) _ qi3 _ (fun i => q138 (q161.run
     (q165.run i))) q241 (@Rep.reidx _ _ _ qi3 _ (@Rep.reidx _ _ _ qi3 q138 q139 q161) q165) :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q164 _ q166 q242 q167 :); have q244 := (Transfer.Prog.rep_read _ _ _ _ _
     (@deval._proof_1 J q133 qi3 q164) _ q243 :); have q245 := (opack_apply qi4 q164 :); have q246 := (@Transfer.Prog.models_push q165.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q236
     (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q236 = q169) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
     Type v) q8 Transfer.Prog.empty q236) q169) q245) (deval qi3 q164) (fun i => ⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i)))))
     (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q111 (q137.run (q161.run (q165.run i))) (q166 i)⟩) (fun i => q138 (q161.run
     (q165.run i)) (q166 i)) q239 q244 :); have q247 := (@Transfer.Prog.models_push q165.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type v) × Type v // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q169 (Transfer.Prog.assumeProof
     ((_ : (_ : PUnit.{1}) × Type v) × Type v) (fun ρ => ρ.1.2 = ρ.2) (q169 = q170) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type v) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
     Type v) q8 Transfer.Prog.empty q169) q170) q171) q172 (fun i => ⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run
     (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q64 (q110.run (q137.run (q161.run (q165.run i)))) (q166 i)⟩) (fun i => cast (itransport._proof_1
     ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19
     (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q111 (q137.run (q161.run (q165.run i))) (q166 i)⟩, q138 (q161.run (q165.run i)) (q166 i)⟩) (q138 (q161.run (q165.run i)) (q166 i))) q208
     (Transfer.Prog.rep_read _ _ _ _ _ q209 _ q246) :); have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q171 q172) _ q247 :); have q249 := (@Transfer.Prog.models_push q165.stage
     ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q170 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
     ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q6 Transfer.Prog.empty I) q41) q168) q173 (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run
     (q165.run i)))))))⟩, fun x => q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) x⟩, q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i)⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12
     (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run
     (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q64 (q110.run (q137.run (q161.run (q165.run i)))) (q166 i)⟩, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run
     (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q111 (q137.run (q161.run
     (q165.run i))) (q166 i)⟩, q138 (q161.run (q165.run i)) (q166 i)⟩) (q138 (q161.run (q165.run i)) (q166 i))⟩) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run
     (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))) (q19 (q63.run (q110.run (q137.run (q161.run (q165.run i))))) (q166 i))⟩, q111 (q137.run (q161.run
     (q165.run i))) (q166 i)⟩, q138 (q161.run (q165.run i)) (q166 i)⟩) (q138 (q161.run (q165.run i)) (q166 i)))) q197 q248 :); have q250 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I q41 q168 q173) _ q249 :);
     have q251 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q156 _ (fun i => (x : q4 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run (q165.run i)))))))) × q12 (q18.run (q63.run
     (q110.run (q137.run (q161.run (q165.run i)))))) x) q191 (@Transfer.Prog.rep_readType _ _ _ _ _ q190) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q156) _ q160 _ (fun i => q162 (q165.run i)) q251
     (Rep.reidx q163 q165) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q164 _ q166 q252 q167 :); have q254 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q156 q160 q164) _ q253 :); (Transfer.tr_eq q156 _
     (pair q23 q168 q172) (ieval q160 q164) _ _ q250 q254 :) :); (@Transfer.tr_all q161.stage J (fun i => q2 (q11.run (q18.run (q63.run (q110.run (q137.run (q161.run i))))))) (fun i => pair q23 (ieval qi2 i) (sec qi4 qi3 i) = ieval q160 i)
     (fun i i_1 => ⟨q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run i))))) (q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1)⟩, q12
     (q18.run (q63.run (q110.run (q137.run (q161.run i))))) (q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1)⟩, q64 (q110.run (q137.run (q161.run i))) i_1⟩, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run
     (q137.run (q161.run i))))) (q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1)⟩, q12 (q18.run (q63.run (q110.run (q137.run (q161.run i))))) (q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1)⟩, q111 (q137.run
     (q161.run i)) i_1⟩, q138 (q161.run i) i_1⟩) (q138 (q161.run i) i_1)⟩) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run (q161.run i))))) (q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1)⟩, q12
     (q18.run (q63.run (q110.run (q137.run (q161.run i))))) (q19 (q63.run (q110.run (q137.run (q161.run i)))) i_1)⟩, q111 (q137.run (q161.run i)) i_1⟩, q138 (q161.run i) i_1⟩) (q138 (q161.run i) i_1))⟩ = q162 i i_1) (@Rep.reidx _ _ _ J _
     (@Rep.reidx _ _ _ J _ q112 q137) q161) q256 :) :); have q259 := (@Transfer.tr_ex q137.stage (Arr J q156) (fun i => q2 (q11.run (q18.run (q63.run (q110.run (q137.run i))))) → (x : q4 (q11.run (q18.run (q63.run (q110.run
     (q137.run i)))))) × q12 (q18.run (q63.run (q110.run (q137.run i)))) x) (fun g => ∀ (i : Obj.El J), pair q23 (ieval qi2 i) (sec qi4 qi3 i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q11.run (q18.run (q63.run (q110.run (q137.run i)))))), ⟨q19
     (q63.run (q110.run (q137.run i))) i_1, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run i)))) (q19 (q63.run (q110.run (q137.run i))) i_1)⟩, q12 (q18.run (q63.run (q110.run (q137.run i)))) (q19
     (q63.run (q110.run (q137.run i))) i_1)⟩, q64 (q110.run (q137.run i)) i_1⟩, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run i)))) (q19 (q63.run (q110.run (q137.run i))) i_1)⟩, q12 (q18.run (q63.run
     (q110.run (q137.run i)))) (q19 (q63.run (q110.run (q137.run i))) i_1)⟩, q111 (q137.run i) i_1⟩, q138 i i_1⟩) (q138 i i_1)⟩) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run i)))) (q19 (q63.run
     (q110.run (q137.run i))) i_1)⟩, q12 (q18.run (q63.run (q110.run (q137.run i)))) (q19 (q63.run (q110.run (q137.run i))) i_1)⟩, q111 (q137.run i) i_1⟩, q138 i i_1⟩) (q138 i i_1))⟩ = g i_1) q159 q258 :); have q262 := (fun
     (q260 : ShelfModel.Sample) => @AutoInt.solve (q2 (q11.run (q18.run (q63.run (q110.run (q137.run q260)))))) ((x : q4 (q11.run (q18.run (q63.run (q110.run (q137.run q260)))))) × q12 (q18.run (q63.run (q110.run (q137.run q260)))) x)
     (fun i => ⟨q19 (q63.run (q110.run (q137.run q260))) i, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run q260)))) (q19 (q63.run (q110.run (q137.run q260))) i)⟩, q12 (q18.run (q63.run (q110.run
     (q137.run q260)))) (q19 (q63.run (q110.run (q137.run q260))) i)⟩, q64 (q110.run (q137.run q260)) i⟩, cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run (q63.run (q110.run (q137.run q260)))) (q19 (q63.run (q110.run
     (q137.run q260))) i)⟩, q12 (q18.run (q63.run (q110.run (q137.run q260)))) (q19 (q63.run (q110.run (q137.run q260))) i)⟩, q111 (q137.run q260) i⟩, q138 q260 i⟩) (q138 q260 i)⟩) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, q12 (q18.run
     (q63.run (q110.run (q137.run q260)))) (q19 (q63.run (q110.run (q137.run q260))) i)⟩, q12 (q18.run (q63.run (q110.run (q137.run q260)))) (q19 (q63.run (q110.run (q137.run q260))) i)⟩, q111 (q137.run q260) i⟩, q138 q260 i⟩)
     (q138 q260 i))⟩) :); (Transfer.doneBase q137.stage _ (Transfer.finish _ _ q259 q262) :) :); (Transfer.discharge _ _ (ISections fun i => ieval qi1 (ieval qi2 i)) _ _ q136 q264 :) :); (Transfer.dischargeProof _ _ _ (fun
     (q65 : Obj.El J) => id (opack_apply qi4 q65)) _ q109 q266 :) :); (Transfer.dischargeProof _ _ _ q24 _ q62 q268 :) :); (Transfer.discharge _ _ q21 _ _ q17 q269 :) :); (Transfer.discharge _ _ q14 _ _ q10 q270 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q271 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q273 :)
   exact AutoInt.of_spec (Transfer.doneClose _ _ q275))

variable (h : IsInternal D) {E : ∀ i, D i → Sort w}

/-- Currying across context extension (dependent). -/
def curry (f : ∀ p : Extend D, E (index p) (h.slot p)) (i : I) (k : D i) : E i k :=
  cast (h.apply_pair E i k) (f (h.pair i k))

@[simp] theorem curry_slot (f : ∀ p : Extend D, E (index p) (h.slot p)) (p : Extend D) :
    h.curry f (index p) (h.slot p) = f p := by
  apply eq_of_heq
  unfold curry
  apply (cast_heq _ _).trans
  rw [pair_slot]

theorem forall_slot (R : ∀ i, D i → Prop) :
    (∀ i k, R i k) ↔ (∀ p : Extend D, R (index p) (h.slot p)) :=
  ⟨fun g _ => g _ _, fun g i k => (h.apply_pair R i k).mp (g _)⟩

theorem internal_slot_pull {J N : Obj} {F : ∀ i, D i → N}
    (hF : IsInternal (fun p : Extend D => F (index p) (h.slot p)))
    {u : J → I} (hu : IsInternal u) {k : ∀ j, D (u j)} (hk : Boxed k) :
    IsInternal (fun j => F (u j) (k j)) := by
  simpa only [Function.comp_def, h.apply_pair F] using
    IsInternal.comp hF (h.pair_internal hu hk)

theorem boxed_slot_pull {J : Obj} {F : ∀ i, D i → Obj.{w}} {y : ∀ i k, F i k}
    (hF : Boxed (fun p : Extend D => y (index p) (h.slot p)))
    {u : J → I} (hu : IsInternal u) {k : ∀ j, D (u j)} (hk : Boxed k) :
    Boxed (fun j => y (u j) (k j)) :=
  h.internal_slot_pull (F := fun i k => ibox (y i k)) hF hu hk

include h in
theorem testable_extend [Testable I] [hD : ∀ i, Testable (D i)] : Testable (Extend D) := by
  have : ∀ i, Testable (ieval (opack D) i) := fun i => by rw [h.opack_apply]; exact hD i
  exact testable_sigma _ _

end IsInternal

end OAI.NumberTheory.RankCircuits.NSA
