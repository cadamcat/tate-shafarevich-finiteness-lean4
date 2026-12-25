-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.HX.Splice
public import OAI.NumberTheory.EllipticRank.Flux.Fold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open HX.Obj
variable {m : Mill z} {α : Type*} {X Y : m.C.Obj} {r : Pool z}
variable {T : NSA.Obj.{0}}

/-- A layout offers a distance if supplied (up to additive constants)
 by a legal family of PP noises. -/
def Offer (r : Pool z) (a : Mold m α) (s : T → α → z.G.R) :=
  ∃ (N : T → a.carrier.Sub) (d : ∀ t, Shade r (N t)) (c : T → z.G.R),
    Legal N ∧ Legal d ∧ Legal c ∧
    ∀ t x, (a.cut x).travel (N t) = s t x + c t

namespace Offer
variable {a b : Mold m α} {s u : T → α → z.G.R}

theorem prod (h : Offer r a s) (k : Offer r b u) :
    Offer r (a.prod b) (fun t x => s t x + u t x) := by
  obtain ⟨M,e,p,hM,he,hp,h⟩ := h
  obtain ⟨N,d,c,hN,hd,hc,k⟩ := k
  refine ⟨fun t => (M t).prod (N t),fun t => Shade.prod (e t) (d t),
    fun t => p t + c t, by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_prod J) (legal_auto a.carrier J)) (legal_auto b.carrier J)) (Plot.app (hM J) a_1)) (Plot.app
                             (hN J) a_1), by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Shade.legal_prod J) (legal_auto a.carrier J)) (legal_auto b.carrier J)) (Plot.app
                                               (hM J) a_1)) (Plot.app (hN J) a_1)) (Plot.app (he J) a_1)) (Plot.app
                                               (hd J) a_1), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (hp J) a)) (Plot.app (hc J) a), fun t x => ?_⟩
  simp only [Mold.prod, Sub.travel_prod,h,k]; ring

theorem via (h : Offer r b s) (f : a.Folds b) (cv : Canvas r a.carrier) : Offer r a s := by
  obtain ⟨N,d,c,hN,hd,hc,k⟩ := h
  obtain ⟨f,w,⟨p⟩,e⟩ := f
  refine ⟨fun t => f.preimage (N t),fun t => (d t).preimage p cv.1,c,
    by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto a.carrier J)) (legal_auto b.carrier J)) (legal_auto f J)) (Plot.app
         (hN J) a_1), by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Shade.legal_preimage J) (legal_auto a.carrier J)) (legal_auto b.carrier J)) (Plot.app (hN J) a_1))
                           (legal_auto f J)) (Plot.app (hd J) a_1)) (legal_auto p J)) (legal_auto cv.1 J), hc, fun t x => ?_⟩
  rw [←e,w.travel_preimage,k]

theorem const {N : b.carrier.Sub} {s : α → z.G.R}
    (d : Shade r N) (c : z.G.R) (e : ∀ x, (b.cut x).travel N = s x + c) :
    Offer r b (fun _ : T => s) :=
  ⟨fun _ => N,fun _ => d,fun _ => c,by exact fun I => plot_fun fun J r x a => legal_auto N J,by exact fun I => plot_fun fun J r_1 x a => legal_auto d J,by exact fun I => plot_fun fun J r x a => legal_auto c J,fun _ => e⟩

end Offer

theorem travel_graph (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    (U.prod V).travel f.graph =
      U.dim + V.dim - 2 * (U ⊓ f.preimage V).dim + X.dim := by
  let g := (Hom.id X).pair f
  have inj : g.Injective := by
    rw [Hom.injective_iff]
    intro x e
    simpa [g] using congrArg El.fst e
  have e : g.image (U ⊓ f.preimage V) = U.prod V ⊓ f.graph := by
    ext
    simp [g,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,El.ext_iff,and_assoc]
    exact fun _ e => by rw [e]

  rw [Sub.travel_inf, ←e, Sub.dim_prod, Hom.dim_graph, inj.dim_image]
  ring

theorem travel_graph_epi {f : X ⟶ₕ Y} (h : f.Surjective) (U : X.Sub) (V : Y.Sub) :
    (U.prod V).travel f.graph = U.travel (f.preimage V) + Y.dim := by
  have s := f.splice_dim ⊤ V
  rw [top_inf_eq, ← Hom.range,h.range,top_sup_eq,Sub.dim_top,Sub.dim_top] at s
  rw [travel_graph,Sub.travel_inf]
  linarith

theorem travel_graph_guard (f : X ⟶ₕ X) (U : X.Sub) :
    (U.prod U).travel f.graph = 2 * spill f U + X.dim := by
  rw [travel_graph,spill, Hom.leak_image,Sub.leak]; ring

variable {I : NSA.Obj.{0}} [z.G.Small I] {A B : I → m.C.Obj}

theorem travel_pi (u v : ∀ i, (A i).Sub) (hA : Legal A)
    (hu : Legal u) (hv : Legal v) :
    (Sub.pi u).travel (Sub.pi v) = Scale.sum fun i => (u i).travel (v i) := by
  unfold Sub.travel
  rw [Scale.sum_add (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (hA J) a)) (Plot.app (hu J) a)) (Plot.app (hv J) a))
    (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (hA J) a)) (Plot.app (hv J) a)) (Plot.app (hu J) a)),Sub.leak_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hu I)
    (hV := by exact fun I => hv I) u v,Sub.leak_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hv I) (hV := by exact fun I => hu I) v u]

theorem travel_pow (U V : X.Sub) :
    (U.pow I).travel (V.pow I) = z.G.res (hcard I) * U.travel V := by
  rw [travel_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hu := by exact fun I_1 => plot_fun fun J r x a => legal_auto U J) (hv := by exact fun I_1 => plot_fun fun J r x a => legal_auto V J) (fun _ => U) (fun _ =>
    V),Scale.sum_const]

theorem spill_block (f : ∀ i, A i ⟶ₕ A i) (u : ∀ i, (A i).Sub)
    (hA : Legal A) (hf : Legal f) (hu : Legal u) :
    spill (Hom.block f) (Sub.pi u) = Scale.sum fun i => spill (f i) (u i) := by
  unfold spill
  rw [Hom.image_block_pi hA hA hf hu]
  exact Sub.leak_pi (hA := by exact fun I => hA I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (Plot.app (hA J) a)) (Plot.app (hf J) a)) (Plot.app
    (hu J) a)) (hV := by exact fun I => hu I) _ _

def Shade.block {f : ∀ i, A i ⟶ₕ B i}
    (d : ∀ i, Shade r (f i).graph)
    (cv : Canvas r ((Πₕ i, A i) ×ₕ (Πₕ i, B i)))
    (hA : Legal A) (hB : Legal B)
    (hf : Legal f) (hd : Legal d) :
    Shade r (Hom.block f).graph :=
  ((Shade.pi (hA := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :))
     (hT := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Hom.legal_graph J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :) (Plot.app (hf J) a :) :)) (hd := by exact fun I => hd I) d).preimage
    (.pi (hA := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :))
       (hp := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_pair J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (Plot.app
                                                             (hA J) a :) :) (Plot.app (hB J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i =>
                                                             B i)) J) :) (legal_auto (Obj.pi fun i => A i) J) :) (Plot.app (hA J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i =>
                                                             ‹Scale.Small z.G I›) :) (hA J) :) a :) :) (legal_auto (Hom.fst (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                             (Hom.legal_comp J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (legal_auto (Obj.pi fun i => B i) J) :) (Plot.app (hB J) a :) :) (Plot.app (Plot.app
                                                             (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small z.G I›) :) (hB J) :) a :) :) (legal_auto (Hom.snd (Obj.pi fun i => A i) (Obj.pi
                                                             fun i => B i)) J) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_comp J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i =>
                                                             B i)) J) :) (legal_auto (Obj.pi fun i => A i) J) :) (Plot.app (hA J) a :) :) (legal_auto (Hom.fst (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (Plot.app (Plot.app (Plot.app
                                                             (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small z.G I›) :) (hA J) :) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J)
                                                             (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small z.G I›) :) (hA J) :) a :) :) (legal_auto (Spell.fst (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) :) (Plot.app (Plot.app
       (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_comp J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (legal_auto (Obj.pi fun i => B i) J) :) (Plot.app (hB J) a :) :) (legal_auto (Hom.snd
       (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small z.G I›) :) (hB J) :) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app
       (Spell.legal_eval J) (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small z.G I›) :) (hB J) :) a :) :) (legal_auto (Spell.snd (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) :)) fun i => ((Spell.eval A i).comp (.fst ..)).pair
      ((Spell.eval B i).comp (.snd ..))) cv.1).move (by
        ext; (rename_i p4_1 p4_2; refine of_eq_true (?_ : (Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) =>
                B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph)) p4_2 ↔ Sub.contains (Hom.block f).graph p4_2) = True);
                refine Eq.trans (?_ : (Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp
                (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph)) p4_2 ↔ Sub.contains
                (Hom.block f).graph p4_2) = ((∀ (i : NSA.Obj.El I), Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i) ↔ ∀ (i : NSA.Obj.El I), Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i))
                (?_ : ((∀ (i : NSA.Obj.El I), Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i) ↔ ∀ (i : NSA.Obj.El I), Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i) = True); refine congr (?_ : Iff
                (Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd
                (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph)) p4_2) = Iff (∀ (i : NSA.Obj.El I), Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval
                (El.snd p4_2) i)) (?_ : Sub.contains (Hom.block f).graph p4_2 = ∀ (a : NSA.Obj.El I), Hom.apply (f a) (El.eval (El.fst p4_2) a) = El.eval (El.snd p4_2) a); refine congrArg Iff (?_ : Sub.contains (Hom.preimage (Hom.pi fun
                (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i)
                (Obj.pi fun (i : NSA.Obj.El I) => B i)))) (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph)) p4_2 = ∀ (a : NSA.Obj.El I), Hom.apply (f a) (El.eval (El.fst p4_2) a) = El.eval (El.snd p4_2) a); refine Eq.trans (?_ : Sub.contains
          (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun
          (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph)) p4_2 = Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph) (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) =>
          Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi
                fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2)) (?_ : Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph) (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) = ∀ (a : NSA.Obj.El I), Hom.apply (f a) (El.eval (El.fst p4_2) a) = El.eval (El.snd p4_2) a); exact propext Hom.mem_preimage; refine Eq.trans (?_ : Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => (f i).graph) (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) = ∀ (i : NSA.Obj.El I), Sub.contains (f i).graph (El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) i)) (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (f a).graph (El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) a)) = ∀ (a : NSA.Obj.El I), Hom.apply (f a) (El.eval (El.fst p4_2) a) = El.eval (El.snd p4_2) a); exact propext (Sub.mem_pi (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :)) (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Hom.legal_graph J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :) (Plot.app (hf J) a :) :))); refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), Sub.contains (f i).graph (El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) i) = (Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i)); intro i; refine Eq.trans (?_ : Sub.contains (f i).graph (El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) i) = (Hom.apply (f i) (El.fst (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i))) = El.snd (El.pair (El.eval
                (El.fst p4_2) i) (El.eval (El.snd p4_2) i)))) (?_ : (Hom.apply (f i) (El.fst (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i))) = El.snd (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i))) = (Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i)); refine Eq.trans (?_ : Sub.contains (f i).graph (El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun (i : NSA.Obj.El I) => A i) (Obj.pi fun (i : NSA.Obj.El I) => B i)))) p4_2) i) = Sub.contains (f i).graph (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i))) (?_ : Sub.contains (f i).graph (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i)) = (Hom.apply (f i) (El.fst (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i))) = El.snd (El.pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i)))); exact congrArg (Sub.contains (f i).graph) (Eq.trans (Hom.eval_pi (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :)) (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pair J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (legal_auto (Obj.pi fun i => A i) J) :) (Plot.app (hA J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => p4_1) :) (hA J) :) a :) :) (legal_auto (Hom.fst (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.prod (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) (legal_auto (Obj.pi fun i => B i) J) :) (Plot.app (hB J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => p4_1) :) (hB J) :) a :) :) (legal_auto (Hom.snd (Obj.pi fun i => A i) (Obj.pi fun i => B i)) J) :) :))) (Eq.trans (Hom.pair_apply (Hom.comp (Hom.eval A i) (Hom.fst (Obj.pi fun i => A i) (Obj.pi fun i => B i))) (Hom.comp (Hom.eval B i) (Hom.snd (Obj.pi fun i => A i) (Obj.pi fun i => B i))) p4_2) (congr (congrArg El.pair (Eq.trans (Hom.comp_apply (Hom.eval A i) (Hom.fst (Obj.pi fun i => A i) (Obj.pi fun i => B i)) p4_2) (congrArg (Hom.apply (Hom.eval A i)) (Hom.fst_apply p4_2)))) (Eq.trans (Hom.comp_apply (Hom.eval B i) (Hom.snd (Obj.pi fun i => A i) (Obj.pi fun i => B i)) p4_2) (congrArg (Hom.apply (Hom.eval B i)) (Hom.snd_apply p4_2)))))); exact propext Hom.mem_graph; exact congr (congrArg Eq (congrArg (Hom.apply (f i)) (El.fst_pair (El.eval (El.fst p4_2) i) (El.eval (El.snd p4_2) i)))) (El.snd_pair (El.eval (El.fst p4_2) i) (El.eval
                (El.snd p4_2) i)); refine Eq.trans (?_ : Sub.contains (Hom.block f).graph p4_2 = (Hom.apply (Hom.block f) (El.fst p4_2) = El.snd p4_2)) (?_ : (Hom.apply (Hom.block f) (El.fst p4_2) = El.snd p4_2) = ∀ (a : NSA.Obj.El I), Hom.apply (f a) (El.eval (El.fst p4_2) a) = El.eval (El.snd p4_2) a); exact propext Hom.mem_graph; refine Eq.trans (?_ : (Hom.apply (Hom.block f) (El.fst p4_2) = El.snd p4_2) = ∀ (i : NSA.Obj.El I), El.eval (Hom.apply (Hom.block f) (El.fst p4_2)) i = El.eval (El.snd p4_2) i) (?_ : (∀ (a : NSA.Obj.El I), El.eval (Hom.apply (Hom.block f) (El.fst p4_2)) a = El.eval (El.snd p4_2) a) = ∀ (a : NSA.Obj.El I), Hom.apply (f a) (El.eval (El.fst p4_2) a) = El.eval (El.snd p4_2) a); exact propext El.pi_ext_iff; exact forall_congr fun i => congrFun' (congrArg Eq (Hom.eval_block (id fun I => hA I) (id fun I => hB I) (id fun I => hf I))) (El.eval (El.snd p4_2) i); exact iff_self (∀ (i : NSA.Obj.El I), Hom.apply (f i) (El.eval (El.fst p4_2) i) = El.eval (El.snd p4_2) i)))

theorem Mold.Folds.flip (a b : Mold m α) : (a.prod b).Folds (b.prod a) := by
  refine ⟨_, ?_,⟨(Spell.snd ..).pair (.fst ..)⟩,?_⟩
  · intro _ z; exact ⟨z.snd.pair z.fst,by simp⟩
  intro x; ext; simp [Mold.prod]; exact and_comm
