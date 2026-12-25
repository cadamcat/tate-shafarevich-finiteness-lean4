-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {X Y Z W : m.C.Obj}
variable {I : NSA.Obj.{0}} [z.G.Small I] {A B : I → m.C.Obj}

namespace Clean

variable {f : X ⟶ₕ Y}

theorem pair {g : X ⟶ₕ Z} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) (hz : Bare Z) :
    Clean (f.pair g) := by
  let a := Spell.fst X (Y ×ₕ Z)
  let b := Spell.snd X (Y ×ₕ Z)
  have x := hx.prod (hy.prod hz)
  have h := hf.washed_graph.viaPre (a.pair ((Spell.fst Y Z).comp b)) x
  have k := hg.washed_graph.viaPre (a.pair ((Spell.snd Y Z).comp b)) x
  change Washed (f.pair g).graph
  convert h.inf k using 1
  ext; simp [HX.Obj.El.ext_iff]

theorem comp {g : Y ⟶ₕ Z} (hg : Clean g) (hf : Clean f)
    (hx : Bare X) (hz : Bare Z) : Clean (g.comp f) := by
  have hy : Bare Y := ⟨hg.zero_num,hf.zero_den⟩
  let p := Spell.fst X (Y ×ₕ Z)
  let q := Spell.snd X (Y ×ₕ Z)
  let r := (Spell.fst Y Z).comp q
  let s := (Spell.snd Y Z).comp q
  have x := hx.prod (hy.prod hz)
  have t := ((hf.washed_graph.viaPre (p.pair r) x).inf
    (hg.washed_graph.viaPre q x)).viaImage (p.pair s) (hx.prod hz)
  change Washed (g.comp f).graph
  convert t using 1
  ext
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,HX.Obj.El.exists_pair,HX.Obj.El.ext_iff,and_assoc]

theorem pi {g : ∀ i, X ⟶ₕ A i} (h : ∀ i, Clean (g i))
    (hx : Bare X) (ha : ∀ i, Bare (A i))
    (hA : Legal A) (hg : Legal g) :
    Clean (Hom.pi g) := by
  let p := Spell.fst X (Πₕ i, A i)
  let q := Spell.snd X (Πₕ i, A i)
  have k := (Washed.pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (legal_auto X J)) (Plot.app (hA J) a))
    (hT := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_graph J) (legal_auto X J)) (Plot.app (hA J) a)) (Plot.app (hg J) a)) fun i => (h i).washed_graph).viaPre
    (Spell.pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (legal_auto X J)) (Plot.app (hA J) a))
       (hp := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_pair J) (legal_auto (Obj.prod X (Obj.pi fun i => A i)) J)) (legal_auto X J)) (Plot.app (hA J) a))
                   (legal_auto (Hom.fst X (Obj.pi fun i => A i)) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.prod X (Obj.pi fun i => A i)) J)) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app
                   (hA J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (hA J)) a)) (legal_auto (Hom.snd X (Obj.pi fun i => A i)) J))) (legal_auto p J)) (Plot.app
       (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_comp J) (legal_auto (Obj.prod X (Obj.pi fun i => A i)) J)) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (legal_auto (Hom.snd X (Obj.pi fun i =>
       A i)) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_eval J) (legal_auto I J)) (plot_proof
       fun i => ‹Scale.Small z.G I›)) (hA J)) a)) (legal_auto q J))) (fun i => p.pair ((Spell.eval A i).comp q)))
    (hx.prod (Bare.pi (hA := by exact fun I => hA I) ha))
  change Washed (Hom.pi g).graph
  convert k using 1
  ext
  rename_i p4_1 p4_2
  refine of_eq_true (?_ : (Obj.Sub.contains (Hom.pi g).graph p4_2 ↔ Obj.Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun
    (i : NSA.Obj.El I) => A i)))) (Obj.Sub.pi fun (i : NSA.Obj.El I) => (g i).graph)) p4_2) = True)
  refine Eq.trans (?_ : (Obj.Sub.contains (Hom.pi g).graph p4_2 ↔ Obj.Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun
    (i : NSA.Obj.El I) => A i)))) (Obj.Sub.pi fun (i : NSA.Obj.El I) => (g i).graph)) p4_2) = ((∀ (i : NSA.Obj.El I), Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i) ↔ ∀ (i : NSA.Obj.El I), Hom.apply (g i)
    (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i)) (?_ : ((∀ (i : NSA.Obj.El I), Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i) ↔ ∀ (i : NSA.Obj.El I), Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval
    (Obj.El.snd p4_2) i) = True)
  refine congr (?_ : Iff (Obj.Sub.contains (Hom.pi g).graph p4_2) = Iff (∀ (i : NSA.Obj.El I), Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i)) (?_ : Obj.Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) =>
    Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) => A i)))) (Obj.Sub.pi fun (i : NSA.Obj.El I) => (g i).graph)) p4_2 = ∀ (a : NSA.Obj.El I), Hom.apply (g a)
    (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) a)
  refine congrArg Iff (?_ : Obj.Sub.contains (Hom.pi g).graph p4_2 = ∀ (a : NSA.Obj.El I), Hom.apply (g a) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) a)
  refine Eq.trans (?_ : Obj.Sub.contains (Hom.pi g).graph p4_2 = (Hom.apply (Hom.pi g) (Obj.El.fst p4_2) = Obj.El.snd p4_2)) (?_ : (Hom.apply (Hom.pi g) (Obj.El.fst p4_2) = Obj.El.snd p4_2) = ∀ (a : NSA.Obj.El I), Hom.apply (g a)
    (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) a)
  exact propext Hom.mem_graph
  refine Eq.trans (?_ : (Hom.apply (Hom.pi g) (Obj.El.fst p4_2) = Obj.El.snd p4_2) = ∀ (i : NSA.Obj.El I), Obj.El.eval (Hom.apply (Hom.pi g) (Obj.El.fst p4_2)) i = Obj.El.eval (Obj.El.snd p4_2) i) (?_ : (∀ (a : NSA.Obj.El I), Obj.El.eval
    (Hom.apply (Hom.pi g) (Obj.El.fst p4_2)) a = Obj.El.eval (Obj.El.snd p4_2) a) = ∀ (a : NSA.Obj.El I), Hom.apply (g a) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) a)
  exact propext Obj.El.pi_ext_iff
  exact forall_congr fun i => congrFun' (congrArg Eq (Hom.eval_pi (_root_.id fun I => hA I) (_root_.id fun I => hg I))) (Obj.El.eval (Obj.El.snd p4_2) i)
  refine Eq.trans (?_ : Obj.Sub.contains (Hom.preimage (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) => A i)))) (Obj.Sub.pi
    fun (i : NSA.Obj.El I) => (g i).graph)) p4_2 = Obj.Sub.contains (Obj.Sub.pi fun (i : NSA.Obj.El I) => (g i).graph) (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp
    (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) => A i)))) p4_2)) (?_ : Obj.Sub.contains (Obj.Sub.pi fun (i : NSA.Obj.El I) => (g i).graph) (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun
    (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) => A i)))) p4_2) = ∀ (a : NSA.Obj.El I), Hom.apply (g a) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) a)
  exact propext Hom.mem_preimage
  refine Eq.trans (?_ : Obj.Sub.contains (Obj.Sub.pi fun (i : NSA.Obj.El I) => (g i).graph) (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi
    fun (i : NSA.Obj.El I) => A i)))) p4_2) = ∀ (i : NSA.Obj.El I), Obj.Sub.contains (g i).graph (Obj.El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i)
    (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) => A i)))) p4_2) i)) (?_ : (∀ (a : NSA.Obj.El I), Obj.Sub.contains (g a).graph (Obj.El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) =>
    A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) => A i)))) p4_2) a)) = ∀ (a : NSA.Obj.El I), Hom.apply (g a) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) a)
  exact propext (Obj.Sub.mem_pi (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (legal_auto X J) :) (Plot.app (hA J) a :) :)) (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app
    (Hom.legal_graph J) (legal_auto X J) :) (Plot.app (hA J) a :) :) (Plot.app (hg J) a :) :)))
  refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), Obj.Sub.contains (g i).graph (Obj.El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi
    fun (i : NSA.Obj.El I) => A i)))) p4_2) i) = (Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i))
  intro i
  refine Eq.trans (?_ : Obj.Sub.contains (g i).graph (Obj.El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) =>
    A i)))) p4_2) i) = (Hom.apply (g i) (Obj.El.fst (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))) = Obj.El.snd (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i)))) (?_ : (Hom.apply (g i) (Obj.El.fst
    (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))) = Obj.El.snd (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))) = (Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i))
  refine Eq.trans (?_ : Obj.Sub.contains (g i).graph (Obj.El.eval (Hom.apply (Hom.pi fun (i : NSA.Obj.El I) => Hom.pair (Hom.fst X (Obj.pi fun (i : NSA.Obj.El I) => A i)) (Hom.comp (Hom.eval A i) (Hom.snd X (Obj.pi fun (i : NSA.Obj.El I) =>
    A i)))) p4_2) i) = Obj.Sub.contains (g i).graph (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))) (?_ : Obj.Sub.contains (g i).graph (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i)) = (Hom.apply (g i)
    (Obj.El.fst (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))) = Obj.El.snd (Obj.El.pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))))
  exact congrArg (Obj.Sub.contains (g i).graph) (Eq.trans (Hom.eval_pi (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (legal_auto X J) :) (Plot.app (hA J) a :) :)) (_root_.id fun I_1 => plot_fun
    fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pair J) (legal_auto (Obj.prod X (Obj.pi fun i => A i)) J) :) (legal_auto X J) :) (Plot.app (hA J) a :) :) (legal_auto (Hom.fst X (Obj.pi fun i => A i)) J) :)
    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.prod X (Obj.pi fun i => A i)) J) :) (legal_auto (Obj.pi fun i => A i) J) :) (Plot.app (hA J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app
    (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => p4_1) :) (hA J) :) a :) :) (legal_auto (Hom.snd X (Obj.pi fun i => A i)) J) :) :))) (Eq.trans (Hom.pair_apply (Hom.fst X (Obj.pi fun i => A i)) (Hom.comp (Hom.eval A i)
    (Hom.snd X (Obj.pi fun i => A i))) p4_2) (congr (congrArg Obj.El.pair (Hom.fst_apply p4_2)) (Eq.trans (Hom.comp_apply (Hom.eval A i) (Hom.snd X (Obj.pi fun i => A i)) p4_2) (congrArg (Hom.apply (Hom.eval A i)) (Hom.snd_apply p4_2))))))
  exact propext Hom.mem_graph
  exact congr (congrArg Eq (congrArg (Hom.apply (g i)) (Obj.El.fst_pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i)))) (Obj.El.snd_pair (Obj.El.fst p4_2) (Obj.El.eval (Obj.El.snd p4_2) i))
  exact iff_self (∀ (i : NSA.Obj.El I), Hom.apply (g i) (Obj.El.fst p4_2) = Obj.El.eval (Obj.El.snd p4_2) i)

theorem block {g : ∀ i, A i ⟶ₕ B i} (h : ∀ i, Clean (g i))
    (ha : ∀ i, Bare (A i)) (hb : ∀ i, Bare (B i))
    (hA : Legal A) (hB : Legal B)
    (hg : Legal g) :
    Clean (Hom.block g) :=
  have x := Bare.pi (hA := by exact fun I => hA I) ha
  pi (hA := by exact fun I => hB I) (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (Plot.app (hB J) a))
                                                (Plot.app (hg J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (hA J)) a)) (fun i => (h i).comp (.spell
    (.eval A i) x (ha i)) x (hb i)) x hb

theorem pow (hf : Clean f) (hx : Bare X) (hy : Bare Y) (I : NSA.Obj.{0}) [z.G.Small I] :
    Clean (f.pow I) :=
  block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hg := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) (fun _ => hf) (fun _ => hx)
    (fun _ => hy)

theorem add {g : X ⟶ₕ Y} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) :
    Clean (f+g) :=
  have hp : Clean (Hom.plus Y) :=
    spell (Spell.ofDesc ((Descends.fst Y Y).add (Descends.snd Y Y))) (hy.prod hy) hy
  hp.comp (hf.pair hg hx hy hy) hx hy

theorem neg (hf : Clean f) (hx : Bare X) (hy : Bare Y) :
    Clean (-f) := by
  have t := hf.comp (Clean.spell (Spell.id X).neg hx hx) hx hy
  rwa [show f.comp (-(Hom.id X)) = -f by ext; simp] at t

theorem sub {g : X ⟶ₕ Y} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) :
    Clean (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.neg hx hy) hx hy

theorem charge_image (h : Clean f) (hf : f.Injective) (U : X.Sub) :
    charge m (f.image U) = charge m U :=
  le_antisymm (h.charge_image_le U) (by
    have s := h.charge_preimage_le (f.image U)
    rwa [hf.preimage_image] at s)

theorem charge_preimage (h : Clean f) (hf : f.Surjective) (V : Y.Sub) :
    charge m (f.preimage V) = charge m V :=
  le_antisymm (h.charge_preimage_le V) (by
    have s := h.charge_image_le (f.preimage V)
    rwa [hf.image_preimage] at s)

theorem bare_src (h : Clean f) (hf : f.Injective) : Bare X := by
  have s := h.charge_image hf ⊥
  rw [Hom.image_bot,h.zero_den] at s
  exact ⟨h.zero_num,s.symm⟩

theorem bare_dst (h : Clean f) (hf : f.Surjective) : Bare Y := by
  have s := h.charge_preimage hf ⊤
  rw [Hom.preimage_top,h.zero_num] at s
  exact ⟨s.symm,h.zero_den⟩

theorem symm {e : X ≃ₕ Y} (h : Clean e.hom) : Clean e.symm.hom := by
  have k := h.washed_graph.viaPre ((Spell.snd Y X).pair (Spell.fst Y X))
    ((h.bare_dst e.surjective).prod (h.bare_src e.injective))
  change Washed e.symm.hom.graph
  convert k using 1
  ext; simp
  rw [←e.apply_inj,e.apply_symm_apply]
  exact eq_comm
