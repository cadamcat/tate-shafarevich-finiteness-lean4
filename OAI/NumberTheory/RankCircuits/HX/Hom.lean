-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Graph

/-!
# Morphisms

These are precisely the additive relations which at the finest
observation are functional (total and single-valued). They are
then functional at every observation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

structure Hom (X Y : C.Obj) where
  graph : (X ×ₕ Y).Sub
  isGraph : graph.IsGraph ⊤

scoped infixr:25 " ⟶ₕ " => Hom

open Obj

namespace Hom

theorem graph_injective : Function.Injective (@graph G kx C X Y) := by
  intro ⟨r,_⟩ ⟨t,_⟩ h
  change r = t at h
  subst t; rfl

@[simp] theorem graph_inj {f g : X ⟶ₕ Y} : f.graph = g.graph ↔ f = g :=
  graph_injective.eq_iff

instance : Law (X ⟶ₕ Y) C.zoneSpace := Law.pull graph

instance : AllLegal (X ⟶ₕ Y) := ⟨fun f => legal_all f.graph⟩

theorem legal_mk : Legal (@Hom.mk G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C)
    (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Obj.Sub (prod (x i) (x_1 i))), Plot (α := fun i => Obj.Sub (prod (x i) (x_1 i)))
    (S := C.zoneSpace) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Sub.IsGraph (x_2 i) ⊤), Plot (α := fun i => Sub.IsGraph (x_2 i) ⊤) (S := trivialSpace Unit) x_3 → Plot (α := fun i => Hom (x i) (x_1 i)) (S := C.zoneSpace) fun i =>
    { graph := x_2 i, isGraph := x_3 i } from fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => {Y : HX.Obj C} → (graph : Obj.Sub (prod x Y)) → Sub.IsGraph graph ⊤ → Hom x Y) fun J r x a => plot_fun (α := fun i => HX.Obj C)
    (β := fun i x_1 => (graph : Obj.Sub (prod (x i) x_1)) → Sub.IsGraph graph ⊤ → Hom (x i) x_1) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.Sub (prod (x (ieval r i)) (x_1 i))) (β := fun i x_2 => Sub.IsGraph x_2 ⊤ → Hom (x (ieval r i))
    (x_1 i)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Sub.IsGraph (x_2 i) ⊤) (β := fun i x_3 => Hom (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i))) fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun i => HX.Obj C) a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex
    (α := fun i => HX.Obj C) a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => Obj.Sub (prod (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2 r_2) x_3 a_3
  refine fun I X hX Y hY R hR h hh => (?_ : Plot (α := fun i => Hom (X i) (Y i)) (S := C.zoneSpace) fun i => { graph := R i, isGraph := h i })
  exact hR

theorem legal_graph : Legal (@graph G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Hom (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).graph from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I X hX Y hY f hf => (?_ : Plot fun i => (f i).graph)
  exact hf

def apply (f : X ⟶ₕ Y) {s} (x : X.El s) : Y.El s := (f.isGraph.atObs s).run x

instance : CoeFun (X ⟶ₕ Y) (fun _ => ∀ {s}, X.El s → Y.El s) := ⟨apply⟩

theorem legal_apply : Legal (fun (X Y : C.Obj) (f : X ⟶ₕ Y) (x : X.El s) => f x) := by
  unfold apply; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C)
    (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Hom (x (ieval r (ieval r_1 j))) (x_1 (ieval r_1 j))) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El
    (Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Obj.El (x (ieval r (ieval r_1 (ieval r_2 j)))) s) (a_3 : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.IsGraph.legal_run J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
    (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
    (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_graph J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
    (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_proof fun
    (i : NSA.Obj.El ↑J_3) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : Hom X Y) {s : Obs G} => Sub.IsGraph.atObs f.isGraph s) (x_2 (ieval r_2 i)))) a_3

theorem pair_mem_graph {x : X.El s} {y : Y.El s} {f : X ⟶ₕ Y} :
    x.pair y ∈ₕ f.graph ↔ f x = y := (f.isGraph.atObs s).mem_iff

@[simp] theorem mem_graph {z : (X ×ₕ Y).El s} {f : X ⟶ₕ Y} :
    z ∈ₕ f.graph ↔ f z.fst = z.snd := by rw [← pair_mem_graph, El.eta]

@[ext] theorem ext {f g : X ⟶ₕ Y} (h : ∀ x : X.El ⊤, f x = g x) : f = g :=
  graph_injective (Sub.ext fun z => by simp [h])

theorem congr {f g : X ⟶ₕ Y} (h : f = g) (x : X.El s) : f x = g x := by rw [h]

@[simp] theorem apply_zero (f : X ⟶ₕ Y) : f (0 : X.El s) = 0 := Sub.IsGraph.run_zero _
@[simp] theorem apply_add (f : X ⟶ₕ Y) (x y : X.El s) : f (x+y) = f x + f y :=
  Sub.IsGraph.run_add _ _ _
@[simp] theorem apply_neg (f : X ⟶ₕ Y) (x : X.El s) : f (-x) = -f x :=
  Sub.IsGraph.run_neg _ _
@[simp] theorem apply_sub (f : X ⟶ₕ Y) (x y : X.El s) : f (x-y) = f x - f y :=
  Sub.IsGraph.run_sub _ _ _

end Hom

def Obj.Sub.toHom (R : (X ×ₕ Y).Sub) (h : R.IsGraph ⊤) : X ⟶ₕ Y := ⟨R,h⟩

theorem Obj.Sub.legal_toHom : Legal (@toHom G kx C) := Hom.legal_mk

@[simp] theorem Obj.Sub.graph_toHom (R : (X ×ₕ Y).Sub) (h : R.IsGraph ⊤) :
    (R.toHom h).graph = R := rfl

theorem Obj.Sub.toHom_apply {R : (X ×ₕ Y).Sub} {h : R.IsGraph ⊤}
    {x : X.El s} {y : Y.El s} : R.toHom h x = y ↔ x.pair y ∈ₕ R := Hom.pair_mem_graph.symm

namespace Hom

def comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) : X ⟶ₕ Z where
  graph := g.graph.after f.graph
  isGraph := Sub.isGraph_of_iff (fun x => g (f x))
    (by simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom])

def pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) : X ⟶ₕ Y ×ₕ Z where
  graph := f.graph.pair g.graph
  isGraph := Sub.isGraph_of_iff (fun x => (f x).pair (g x)) (by simp [El.ext_iff])

theorem legal_comp : Legal (@comp G kx C) := by unfold comp; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_after J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                                     (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
                                                     (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app
                                                     (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_graph J_4) (Plot.app
                                                     (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app
                                                     (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_graph J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) a_4 :) :) :) (plot_proof fun i => comp._proof_1 (x_3
  (ieval r_3 i)) (x_4 i)) :)
theorem legal_pair : Legal (@pair G kx C) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pair J_4) (Plot.app
                                                     (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app
                                                     (Plot.app (legal_graph J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app (Plot.app
                                                     (legal_graph J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) a_4 :) :) :) (plot_proof fun i => pair._proof_2 (x_3 (ieval r_3 i)) (x_4 i)) :)

@[simp] theorem comp_apply (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (x : X.El s) :
    g.comp f x = g (f x) := by
  rw [← pair_mem_graph]; simp [comp,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

@[simp] theorem pair_apply (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (x : X.El s) :
    f.pair g x = (f x).pair (g x) := by rw [← pair_mem_graph]; simp [pair]

end Hom

namespace Descends

variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

/-- The map induced from a wire map on the quotient. -/
def hom : X ⟶ₕ Y where
  graph := ((id X).pair h).push ⊤
  isGraph := Sub.isGraph_of_iff h.act
    (by simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,pair_act
          (id X) h])

theorem legal_hom : Legal (@hom G kx C) := by unfold hom; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_mk J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                   (plot_id J_3) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_push J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                   (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.app (legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                   (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
                                                   (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_3) (Plot.app
                                                   (legal_wire J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                   (plot_id J_3) :) :) :) :) :) :) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                   (plot_id J_3) :) :) :) :) :) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Knobs.Coherent.legal_id J_3) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                   (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                   (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (plot_proof fun i => hom._proof_2 (x_3 i)) :) (Plot.app (Sub.legal_top J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                   (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) :) (plot_proof fun i => hom._proof_3 (x_3 i)) :)

theorem hom_apply (x : X.El s) : h.hom x = h.act x := by
  rw [← Hom.pair_mem_graph]
  simp [hom,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,pair_act
    (id X) h]

@[simp] theorem hom_view (p : C.Pin s X.wire) (hp : p ∈ₕ X.num) :
    h.hom (X.view p hp) = Y.view (C.act f p) (h.num hp) := by rw [hom_apply,act_view]

end Descends

namespace Hom

def id (X : C.Obj) : X ⟶ₕ X := (Descends.id X).hom
def fst (X Y : C.Obj) : X ×ₕ Y ⟶ₕ X := (Descends.fst X Y).hom
def snd (X Y : C.Obj) : X ×ₕ Y ⟶ₕ Y := (Descends.snd X Y).hom
def inl (X Y : C.Obj) : X ⟶ₕ X ×ₕ Y := (Descends.inl X Y).hom
def inr (X Y : C.Obj) : Y ⟶ₕ X ×ₕ Y := (Descends.inr X Y).hom
def swap (X Y : C.Obj) : X ×ₕ Y ⟶ₕ Y ×ₕ X := (snd ..).pair (fst ..)

theorem legal_id : Legal (@id G kx C) := by unfold id; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J) a) a) (Plot.app (Knobs.Coherent.legal_id J) (Plot.app (legal_wire J) a)))
                                              (plot_proof fun i => Descends.id (x i))
theorem legal_fst : Legal (@fst G kx C) := by unfold fst; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app
                                                (Knobs.Coherent.legal_fst J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) a_1))) (plot_proof
  fun i => Descends.fst (x (ieval r i)) (x_1 i))
theorem legal_snd : Legal (@snd G kx C) := by unfold snd; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) a_1) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_1) (Plot.app (legal_wire J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i => Descends.snd (x (ieval r i)) (x_1 i))
theorem legal_inl : Legal (@inl G kx C) := by unfold inl; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_prod J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app
                                                (Knobs.Coherent.legal_inl J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) a_1))) (plot_proof
  fun i => Descends.inl (x (ieval r i)) (x_1 i))
theorem legal_inr : Legal (@inr G kx C) := by unfold inr; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) a_1) (Plot.app (Plot.app (legal_prod J_1)
                                                (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (Knobs.Coherent.legal_inr J_1) (Plot.app (legal_wire J_1) (Plot.app
                                                (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i => Descends.inr (x (ieval r i)) (x_1 i))
theorem legal_swap : Legal (@swap G kx C) := by unfold swap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_1) (Plot.app (Plot.app (legal_prod J_1)
                                                  (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) a_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
                                                  (Plot.app (legal_snd J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (legal_fst J_1) (Plot.app (Plot.asLegal a J_1)
  (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)

variable (x : X.El s) (y : Y.El s) (z : (X ×ₕ Y).El s)

@[simp] theorem id_apply : id X x = x := by simp [id,Descends.hom_apply]
@[simp] theorem fst_apply : fst X Y z = z.fst := by simp [fst,Descends.hom_apply]
@[simp] theorem snd_apply : snd X Y z = z.snd := by simp [snd,Descends.hom_apply]
@[simp] theorem inl_apply : inl X Y x = x.pair 0 := by simp [inl,Descends.hom_apply]
@[simp] theorem inr_apply : inr X Y y = El.pair 0 y := by simp [inr,Descends.hom_apply]
@[simp] theorem swap_apply : swap X Y z = z.snd.pair z.fst := by simp [swap]

def plus (X : C.Obj) : X ×ₕ X ⟶ₕ X :=
  ((Descends.fst X X).add (Descends.snd ..)).hom

theorem legal_plus : Legal (@plus G kx C) := by unfold plus; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => Plot.app (Plot.app (Plot.app (Plot.app
                                                  (Descends.legal_hom J) (Plot.app (Plot.app (legal_prod J) a) a)) a) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hadd J) (Plot.app (legal_wire J) (Plot.app (Plot.app
                                                  (legal_prod J) a) a))) (Plot.app (legal_wire J) a)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (legal_wire J) a)) (Plot.app (legal_wire J) a))) (Plot.app (Plot.app
                                                  (Knobs.Coherent.legal_snd J) (Plot.app (legal_wire J) a)) (Plot.app (legal_wire J) a)))) (plot_proof fun (i : NSA.Obj.El ↑J) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} (X : HX.Obj C) =>
  Descends.add (Descends.fst X X) (Descends.snd X X)) (x i))

@[simp] theorem plus_apply (z : (X ×ₕ X).El s) :
    plus X z = z.fst + z.snd := by
  induction z using El.ind; simp [plus]

instance : Zero (X ⟶ₕ Y) := ⟨(Descends.zero X Y).hom⟩
instance : Add (X ⟶ₕ Y) := ⟨fun f g => (plus Y).comp (f.pair g)⟩
instance : Neg (X ⟶ₕ Y) := ⟨fun f => f.comp ((Descends.id X).neg.hom)⟩

@[simp] theorem zero_apply : (0 : X ⟶ₕ Y) x = 0 := by
  induction x using El.ind
  change (Descends.zero X Y).hom _ = _
  simp

@[simp] theorem add_apply (f g : X ⟶ₕ Y) (x : X.El s) :
    (f + g) x = f x + g x := by change (plus Y).comp _ x = _; simp

@[simp] theorem neg_apply (f : X ⟶ₕ Y) (x : X.El s) : (-f) x = -f x := by
  change f.comp _ x = _
  rw [comp_apply, ← apply_neg]
  congr 1
  induction x using El.ind; simp

instance : AddCommGroup (X ⟶ₕ Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ => by simp [add_assoc]
  zero_add _ := ext fun _ => by simp
  add_zero _ := ext fun _ => by simp
  neg_add_cancel _ := ext fun _ => by simp
  add_comm _ _ := ext fun _ => by simp [add_comm]

@[simp] theorem sub_apply (f g : X ⟶ₕ Y) (x : X.El s) :
    (f - g) x = f x - g x := by simp [sub_eq_add_neg]

theorem legal_zero : Legal (fun X Y : C.Obj => (0 : X ⟶ₕ Y)) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                     (legal_ieval_const r J_1) (plot_id J_1)))) a_1) (Plot.app (Plot.app (Knobs.Coherent.legal_zero J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                     (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) a_1))) (plot_proof fun i => Descends.zero (x (ieval r i)) (x_1 i))
theorem legal_add : Legal (fun (X Y : C.Obj) (f g : X ⟶ₕ Y) => f+g) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                                            (Plot.app (Plot.app (legal_comp J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                            (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_prod J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                            (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                            (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                                            (legal_plus J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_pair J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
theorem legal_neg : Legal (fun (X Y : C.Obj) (f : X ⟶ₕ Y) => -f) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                                         (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                                            (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                            (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) (Plot.app (Plot.app (Plot.app
  (Plot.app (Descends.legal_hom J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_neg J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app
  (Knobs.Coherent.legal_id J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :) :) (@plot_proof J_2 (fun i => Descends (x
  (ieval r (ieval r_1 i))) (x (ieval r (ieval r_1 i))) (-Knobs.id (x (ieval r (ieval r_1 i))).wire)) fun i => instNeg._proof_1) :) :)
theorem legal_sub : Legal (fun (X Y : C.Obj) (f g : X ⟶ₕ Y) => f-g) := by
  simp only [sub_eq_add_neg]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (legal_add J_3) (Plot.app
    (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (legal_neg J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
    (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
    (plot_id J_3))))) a_3)

variable {W : C.Obj}

def prod (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) : X ×ₕ Z ⟶ₕ Y ×ₕ W :=
  (f.comp (fst ..)).pair (g.comp (snd ..))

def copair (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) : X ×ₕ Y ⟶ₕ Z :=
  f.comp (fst ..) + g.comp (snd ..)

theorem legal_prod : Legal (@prod G kx C) := by unfold prod; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                  fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
                                                  (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                  (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
                                                  (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                  (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                  (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app
                                                  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5)
                                                  (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                  (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                  (plot_id J_5))))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Plot.app (Plot.app (legal_fst J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
                                                  (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                  (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5) (Plot.app (Plot.app (legal_snd J_5) (Plot.app
  (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
  (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))
theorem legal_copair : Legal (@copair G kx C) := by unfold copair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                      (Plot.app (Plot.app (Plot.app (legal_add J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                      (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                      (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                      (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (Plot.app (Plot.app
                                                      (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                      (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                      (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (legal_fst J_4) (Plot.app
                                                      (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                      (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                      (plot_id J_4)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4) (Plot.app (Plot.app (legal_snd J_4) (Plot.app
  (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))

@[simp] theorem prod_apply (f : X ⟶ₕ Y) (g : Z ⟶ₕ W) (z : (X ×ₕ Z).El s) :
    f.prod g z = (f z.fst).pair (g z.snd) := by simp [prod]

@[simp] theorem copair_apply (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) (z : (X ×ₕ Y).El s) :
    f.copair g z = f z.fst + g z.snd := by simp [copair]

@[simp] theorem id_comp (f : X ⟶ₕ Y) : (id Y).comp f = f := by ext; simp
@[simp] theorem comp_id (f : X ⟶ₕ Y) : f.comp (id X) = f := by ext; simp

theorem comp_assoc (h : Z ⟶ₕ W) (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; simp

end Hom
end OAI.NumberTheory.RankCircuits.HX
