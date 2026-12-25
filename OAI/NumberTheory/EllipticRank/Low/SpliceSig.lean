-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.SpliceArr

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

abbrev Reel.knobs (r : Reel) : Knobs where
  Wire := Cable r
  Arr := Cable.Link
  ar := r.L.Small
  prodCore := Cable.prod
  idCore := Cable.id
  compCore := Cable.comp
  pairCore := Cable.pair
  fstCore := Cable.fst
  sndCore := Cable.snd
  inlCore := Cable.inl
  inrCore := Cable.inr
  piCore := Cable.pi
  tupleCore := Cable.tuple
  evalCore := Cable.eval
  diagCore := Cable.diag
  singleCore := Cable.single
  subtotalCore := Cable.subtotal

namespace Cable
variable {r : Reel} {a b c : r.knobs.Wire} {I : NSA.Obj.{0}}

/-- Underlying upstairs wire of the cable. -/
abbrev core : r.knobs.Wire → r.K.Wire := w

/-- Underlying arrow. -/
abbrev up : r.knobs.Arr a b → r.K.Arr (core a) (core b) := baseMap

theorem legal_core : Legal (@core r) := legal_w
theorem legal_up : Legal (@up r) := legal_base

open Knobs

theorem core_prod : core (Knobs.prod a b) = Knobs.prod (core a) (core b) := rfl

theorem core_pi (A : I → r.knobs.Wire) :
    core (Knobs.pi A) = Knobs.pi (fun i => core (A i)) := rfl

theorem up_id : up (Knobs.id a) = Knobs.id (core a) := rfl

theorem up_comp (g : r.knobs.Arr b c) (f : r.knobs.Arr a b) :
    up (g.comp f) = (up g).comp (up f) := rfl

theorem up_zero : up (0 : r.knobs.Arr a b) = 0 := rfl

theorem up_add (f g : r.knobs.Arr a b) : up (f + g) = up f + up g := rfl

theorem up_neg (f : r.knobs.Arr a b) : up (-f) = -up f := rfl

theorem up_sub (f g : r.knobs.Arr a b) : up (f - g) = up f - up g := rfl

theorem up_pair (f : r.knobs.Arr c a) (g : r.knobs.Arr c b) :
    up (f.pair g) = (up f).pair (up g) := rfl

theorem up_fst : up (Knobs.fst a b) = Knobs.fst (core a) (core b) := rfl
theorem up_snd : up (Knobs.snd a b) = Knobs.snd (core a) (core b) := rfl
theorem up_inl : up (Knobs.inl a b) = Knobs.inl (core a) (core b) := rfl
theorem up_inr : up (Knobs.inr a b) = Knobs.inr (core a) (core b) := rfl

section
variable [r.L.Small I] {A : I → r.knobs.Wire}

theorem up_tuple {f : ∀ i, r.knobs.Arr a (A i)} (hA : Legal A) (hf : Legal f) :
    up (Knobs.tuple f) = Knobs.tuple (fun i => up (f i)) := tuple_map hA hf

theorem up_eval (hA : Legal A) (i : I) :
    up (Knobs.eval A i) = Knobs.eval (fun i => core (A i)) i := eval_map hA i

theorem up_single (hA : Legal A) (i : I) :
    up (Knobs.single A i) = Knobs.single (fun i => core (A i)) i := single_map hA i

theorem up_diag : up (Knobs.diag I a) = Knobs.diag I (core a) := diag_map

theorem up_subtotal (p : IPred I) :
    up (Knobs.subtotal a p) = Knobs.subtotal (core a) p := subtotal_map p
end

theorem plotUp {P : Probe} {a b : P → r.knobs.Wire} {f : ∀ p, r.knobs.Arr (a p) (b p)}
    (h : Plot (fun p => up (f p))) : Plot f := h

theorem byUp {f g : r.knobs.Arr a b} (e : up f = up g) : f = g := byBase e

private theorem legComp : Legal (@Arr.comp r.knobs) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr
    (x_1 i) (x_2 i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x i) (x_1 i)), Plot x_4 → Plot fun i => Arr.comp (x_3 i) (x_4 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun
    fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => plot_fun fun J_4 r_5 x_4 a => h J_4 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) r_5)
    (fun j => x_1 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4) r_5) (fun j => x_2 (ieval r_4 (ieval r_5 j))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_4) r_5) (fun j => x_3
    (ieval r_5 j)) (Plot.reindex ‹Plot x_3› r_5) x_4 ‹Plot x_4›
  refine fun P a ha b hb c hc g hg f hf => (?_ : Plot fun i => Arr.comp (g i) (f i))
  refine plotUp ?_
  dsimp only [up_comp]
  exact Plot.app
          (Plot.app
            (Plot.app
              (Plot.app (Plot.app (Coherent.legal_comp P) (Plot.app (legal_core P) ha))
                (Plot.app (legal_core P) hb))
              (Plot.app (legal_core P) hc))
            (Plot.app (Plot.app (Plot.app (legal_up P) hb) hc) hg))
          (Plot.app (Plot.app (Plot.app (legal_up P) ha) hb) hf)

private theorem smallAr [h : r.knobs.Ar I] : r.L.Small I := h.size
attribute [local instance] smallAr

private theorem legEval :
    Legal (fun I [r.knobs.Ar I] => @Knobs.eval r.knobs I) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Ar (Reel.knobs r) (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → (Reel.knobs r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i)), Plot x_3 → Plot fun i => Knobs.eval (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun
    fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
  refine fun P I hI h _h A hA i hi => (?_ : Plot fun i_1 => Knobs.eval (A i_1) (i i_1))
  refine plotUp ?_
  simp only [up_eval (hA.legal _)]
  dsimp only [core_pi]
  exact Plot.app
          (Plot.app (Plot.app (Plot.app (Coherent.legal_eval P) hI) (plot_proof fun i => r.K.arity))
            (plot_fun fun J r_1 x a =>
              Plot.app (legal_core J)
                (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J)))
                  ‹Plot x›)))
          hi


instance arLow [r.L.Small I] : r.knobs.Ar I := ⟨inferInstance⟩

theorem up_block [r.L.Small I] {A B : I → r.knobs.Wire}
    {f : ∀ i, r.knobs.Arr (A i) (B i)} (hA : Legal A) (hB : Legal B) (hf : Legal f) :
    up (Knobs.block f) = Knobs.block (fun i => up (f i)) := by
  unfold block
  rw [up_tuple hB (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legComp J) (legal_auto (Knobs.pi A) J)) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))
                        (Plot.app (Plot.app (Plot.app (Plot.app (legEval J) (legal_auto I J)) (plot_proof fun i => arLow)) (hA J)) ‹Plot x›))]
  simp only [up_comp, up_eval hA]

instance : r.knobs.Coherent where
  legal_zero := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot (α := fun i => (Reel.knobs r).Wire) (S := internalSpace Dyn) x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot (α := fun i => (Reel.knobs r).Wire)
      (S := internalSpace Dyn) x_1 → Plot (α := fun i => (Reel.knobs r).Arr (x i) (x_1 i)) (S := internalSpace Dyn) fun i => 0 from fun I => plot_fun (α := fun i => (Reel.knobs r).Wire) (β := fun i x =>
      (B : (Reel.knobs r).Wire) → (Reel.knobs r).Arr x B) fun J r_1 x a => plot_fun (α := fun i => (Reel.knobs r).Wire) (β := fun i => (Reel.knobs r).Arr (x i)) fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex
      (α := fun i => (Reel.knobs r).Wire) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => (Reel.knobs r).Wire) (S := internalSpace Dyn) x› r_2) x_1 ‹Plot (α := fun i => (Reel.knobs r).Wire) (S := internalSpace Dyn) x_1›
    refine fun P a ha b hb => (?_ : Plot (α := fun i => (Reel.knobs r).Arr (a i) (b i)) (S := internalSpace Dyn) fun i => 0)
    refine plotUp ?_
    dsimp only [up_zero]
    exact Plot.app (Plot.app (Coherent.legal_zero P) (Plot.app (legal_core P) ha))
            (Plot.app (legal_core P) hb)
  legal_hadd := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x i)
      (x_1 i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x i) (x_1 i)), Plot x_3 → Plot fun i => x_2 i + x_3 i from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun
      fun J_3 r_4 x_3 a => h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4)
      (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
    refine fun P a ha b hb f hf g hg => (?_ : Plot fun i => f i + g i)
    refine plotUp ?_
    dsimp only [up_add]
    exact Plot.app (Plot.app (Plot.app (legal_up P) ha) hb)
            (plot_subtype_mk
              (Plot.app
                (Plot.app
                  (Plot.app (Plot.app (Coherent.legal_hadd P) (Plot.app (legal_w P) ha))
                    (Plot.app (legal_w P) hb))
                  (plot_val hf))
                (plot_val hg)))
  legal_neg := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x i) (x_1 i)), Plot x_2 → Plot fun i =>
      -x_2 i from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) (fun j => x_1 (ieval r_3 j))
      (Plot.reindex ‹Plot x_1› r_3) x_2 ‹Plot x_2›
    refine fun P a ha b hb f hf => (?_ : Plot fun i => -f i)
    refine plotUp ?_
    dsimp only [up_neg]
    exact Plot.app (Plot.app (Plot.app (legal_up P) ha) hb)
            (plot_subtype_mk
              (Plot.app
                (Plot.app (Plot.app (Coherent.legal_neg P) (Plot.app (legal_w P) ha))
                  (Plot.app (legal_w P) hb))
                (plot_val hf)))
  legal_hsub := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x i)
      (x_1 i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x i) (x_1 i)), Plot x_3 → Plot fun i => x_2 i - x_3 i from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun
      fun J_3 r_4 x_3 a => h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4)
      (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
    refine fun P a ha b hb f hf g hg => (?_ : Plot fun i => f i - g i)
    refine plotUp ?_
    dsimp only [up_sub]
    exact Plot.app (Plot.app (Plot.app (legal_up P) ha) hb)
            (plot_subtype_mk
              (Plot.app
                (Plot.app
                  (Plot.app (Plot.app (Coherent.legal_hsub P) (Plot.app (legal_w P) ha))
                    (Plot.app (legal_w P) hb))
                  (plot_val hf))
                (plot_val hg)))
  legal_id := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → Plot fun i => Knobs.id (x i) from fun I => plot_fun fun J r_1 x a => h J x ‹Plot x›
    refine fun P a ha => (?_ : Plot fun i => Knobs.id (a i))
    refine plotUp ?_
    dsimp only [up_id]
    exact Plot.app (Coherent.legal_id P) (Plot.app (legal_core P) ha)
  legal_pair := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr
      (x_2 i) (x i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (Reel.knobs r).Arr (x_2 i) (x_1 i)), Plot x_4 → Plot fun i => Arr.pair (x_3 i) (x_4 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun
      fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => plot_fun fun J_4 r_5 x_4 a => h J_4 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) r_5)
      (fun j => x_1 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4) r_5) (fun j => x_2 (ieval r_4 (ieval r_5 j))) (Plot.reindex (Plot.reindex ‹Plot x_2› r_4) r_5) (fun j => x_3
      (ieval r_5 j)) (Plot.reindex ‹Plot x_3› r_5) x_4 ‹Plot x_4›
    refine fun P a ha b hb c hc f hf g hg => (?_ : Plot fun i => Arr.pair (f i) (g i))
    refine plotUp ?_
    dsimp only [up_pair,core_prod]
    exact Plot.app
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Coherent.legal_pair P) (Plot.app (legal_core P) ha))
                  (Plot.app (legal_core P) hb))
                (Plot.app (legal_core P) hc))
              (Plot.app (Plot.app (Plot.app (legal_up P) hc) ha) hf))
            (Plot.app (Plot.app (Plot.app (legal_up P) hc) hb) hg)
  legal_fst := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → Plot fun i => Knobs.fst (x i) (x_1 i) from fun I => plot_fun fun J r_1 x a => plot_fun
      fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex ‹Plot x› r_2) x_1 ‹Plot x_1›
    refine fun P a ha b hb => (?_ : Plot fun i => Knobs.fst (a i) (b i))
    refine plotUp ?_
    dsimp only [up_fst,core_prod]
    exact Plot.app (Plot.app (Coherent.legal_fst P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
  legal_snd := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → Plot fun i => Knobs.snd (x i) (x_1 i) from fun I => plot_fun fun J r_1 x a => plot_fun
      fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex ‹Plot x› r_2) x_1 ‹Plot x_1›
    refine fun P a ha b hb => (?_ : Plot fun i => Knobs.snd (a i) (b i))
    refine plotUp ?_
    dsimp only [up_snd,core_prod]
    exact Plot.app (Plot.app (Coherent.legal_snd P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
  legal_inl := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → Plot fun i => Knobs.inl (x i) (x_1 i) from fun I => plot_fun fun J r_1 x a => plot_fun
      fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex ‹Plot x› r_2) x_1 ‹Plot x_1›
    refine fun P a ha b hb => (?_ : Plot fun i => Knobs.inl (a i) (b i))
    refine plotUp ?_
    dsimp only [up_inl,core_prod]
    exact Plot.app (Plot.app (Coherent.legal_inl P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
  legal_inr := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_1 → Plot fun i => Knobs.inr (x i) (x_1 i) from fun I => plot_fun fun J r_1 x a => plot_fun
      fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex ‹Plot x› r_2) x_1 ‹Plot x_1›
    refine fun P a ha b hb => (?_ : Plot fun i => Knobs.inr (a i) (b i))
    refine plotUp ?_
    dsimp only [up_inr,core_prod]
    exact Plot.app (Plot.app (Coherent.legal_inr P) (Plot.app (legal_core P) ha)) (Plot.app (legal_core P) hb)
  legal_comp := legComp
  legal_prod := legal_prod
  legal_eval := legEval
  legal_pi := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Ar (Reel.knobs r) (x i)), Plot (α := fun i => Ar (Reel.knobs r) (x i))
      (S := trivialSpace Unit) x_1 → Plot (α := fun i => (NSA.Obj.El (x i) → (Reel.knobs r).Wire) → (Reel.knobs r).Wire) (S := Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (internalSpace Dyn)) fun i => Knobs.pi from
      fun I => plot_fun (α := fun i => Obj) (β := fun i x => [Ar (Reel.knobs r) x] → (NSA.Obj.El x → (Reel.knobs r).Wire) → (Reel.knobs r).Wire) fun J r_1 x a => plot_fun (α := fun i => Ar (Reel.knobs r) (x i)) (β := fun i x_1 =>
      (NSA.Obj.El (x i) → (Reel.knobs r).Wire) → (Reel.knobs r).Wire) fun J_1 r_2 x_1 a => h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex (α := fun i => Obj) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => Obj)
      (S := internalSpace Dyn) x› r_2) x_1 ‹Plot (α := fun i => Ar (Reel.knobs r) (x (ieval r_2 i))) (S := trivialSpace Unit) x_1›
    refine fun P I hI h _h => (?_ : Plot (α := fun i => (NSA.Obj.El (I i) → (Reel.knobs r).Wire) → (Reel.knobs r).Wire) (S := Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (internalSpace Dyn)) fun i => Knobs.pi)
    change Plot (fun p => @pi r (I p))
    exact Plot.app (Plot.app (legal_pi P) hI) (plot_proof fun i => smallAr)
  legal_tuple := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Obj), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Ar (Reel.knobs r) (x_1 i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
      (x_1 i) → (Reel.knobs r).Wire), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x_1 i)) → (Reel.knobs r).Arr (x i) (x_3 i i_1)), Plot x_4 → Plot fun i => Knobs.tuple (x_4 i) from fun I => plot_fun fun J r_1 x a =>
      plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => plot_fun fun J_4 r_5 x_4 a => h J_4 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
      (Plot.reindex ‹Plot x› r_2) r_3) r_4) r_5) (fun j => x_1 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4) r_5) (fun j => x_2 (ieval r_4 (ieval r_5 j))) (Plot.reindex
      (Plot.reindex ‹Plot x_2› r_4) r_5) (fun j => x_3 (ieval r_5 j)) (Plot.reindex ‹Plot x_3› r_5) x_4 ‹Plot x_4›
    refine fun P a ha I hI h _h A hA f hf => (?_ : Plot fun i => Knobs.tuple (f i))
    refine plotUp ?_
    simp only [up_tuple (hA.legal _) (hf.legal _)]
    dsimp only [core_pi]
    exact Plot.app
            (Plot.app
              (Plot.app (Plot.app (Plot.app (Coherent.legal_tuple P) (Plot.app (legal_core P) ha)) hI)
                (plot_proof fun i => r.K.arity))
              (plot_fun fun J r_1 x a =>
                Plot.app (legal_core J)
                  (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J)))
                    ‹Plot x›)))
            (plot_fun fun J r_1 x a_1 =>
              Plot.app
                (Plot.app
                  (Plot.app (legal_up J)
                    (Plot.app (Plot.asLegal ha J) (Plot.app (legal_ieval_const r_1 J) (plot_id J))))
                  (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J)))
                    ‹Plot x›))
                (Plot.app (Plot.app (Plot.asLegal hf J) (Plot.app (legal_ieval_const r_1 J) (plot_id J)))
                  ‹Plot x›))

  legal_diag := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Ar (Reel.knobs r) (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_2 → Plot fun i => Knobs.diag (x i) (x_2 i) from
      fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) (fun j => x_1 (ieval r_3 j))
      (Plot.reindex ‹Plot x_1› r_3) x_2 ‹Plot x_2›
    refine fun P I hI h _h a ha => (?_ : Plot fun i => Knobs.diag (I i) (a i))
    refine plotUp ?_
    simp only [up_diag]
    dsimp only [core_pi]
    exact Plot.app (Plot.app (Plot.app (Coherent.legal_diag P) hI) (plot_proof fun i => r.K.arity))
            (Plot.app (legal_core P) ha)
  legal_single := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Ar (Reel.knobs r) (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
      (x i) → (Reel.knobs r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i)), Plot x_3 → Plot fun i => Knobs.single (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun
      fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex
      (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
    refine fun P I hI h _h A hA i hi => (?_ : Plot fun i_1 => Knobs.single (A i_1) (i i_1))
    refine plotUp ?_
    simp only [up_single (hA.legal _)]
    dsimp only [core_pi]
    exact Plot.app
            (Plot.app (Plot.app (Plot.app (Coherent.legal_single P) hI) (plot_proof fun i => r.K.arity))
              (plot_fun fun J r_1 x a =>
                Plot.app (legal_core J)
                  (Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r_1 J) (plot_id J)))
                    ‹Plot x›)))
            hi
  legal_subtotal := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Ar (Reel.knobs r) (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → (Reel.knobs r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
      (IPred (x i))), Plot x_3 → Plot fun i => Knobs.subtotal (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => h J_3 (fun j => x (ieval r_2
      (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j))
      (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
    refine fun P I hI h _h a ha p hp => (?_ : Plot fun i => Knobs.subtotal (a i) (p i))
    refine plotUp ?_
    simp only [up_subtotal]
    dsimp only [core_pi]
    exact Plot.app
            (Plot.app (Plot.app (Plot.app (Coherent.legal_subtotal P) hI) (plot_proof fun i => r.K.arity))
              (Plot.app (legal_core P) ha))
            hp

  fst_inl a b := byUp (Coherent.fst_inl (core a) (core b))
  fst_inr a b := byUp (Coherent.fst_inr (core a) (core b))
  snd_inl a b := byUp (Coherent.snd_inl (core a) (core b))
  snd_inr a b := byUp (Coherent.snd_inr (core a) (core b))
  sum_id a b := byUp (Coherent.sum_id (core a) (core b))
  fst_pair f g := byUp (Coherent.fst_pair (up f) (up g))
  snd_pair f g := byUp (Coherent.snd_pair (up f) (up g))

  eval_diag a i := byUp (by
    rw [up_comp, up_eval (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J), up_diag]
    exact Coherent.eval_diag _ _)
  subtotal_empty := byUp (by rw [up_subtotal]; exact Coherent.subtotal_empty)
  subtotal_plus a _ _ hi := byUp (by
    rw [up_add, up_subtotal, up_subtotal, up_eval (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J)]
    exact Coherent.subtotal_plus _ hi)
  eval_tuple hA hf := byUp (by
    rw [up_comp, up_eval hA, up_tuple hA hf]
    exact Coherent.eval_tuple (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›))
      (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_up J) (legal_auto p4_3 J)) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))))

  eval_single_self hA := byUp (by
    rw [up_comp, up_eval hA, up_single hA]
    exact Coherent.eval_single_self (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)))
  eval_single_of_ne h hA := byUp (by
    rw [up_comp, up_eval hA, up_single hA]
    exact Coherent.eval_single_of_ne h (by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)))
  codiag_single a i := byUp (by
    rw [up_comp, up_single (by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto a J), codiag, up_subtotal]
    exact Coherent.codiag_single _ _)
  comp_codiag f := byUp (by
    rw [up_comp, up_comp, up_block (by (rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r_1 x a => legal_auto p4_3 J)) (by (rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r_1 x a => legal_auto p4_4 J))
      (by exact fun I => plot_fun fun J r_1 x a => legal_auto f J)]
    unfold codiag
    rw [up_subtotal, up_subtotal]
    exact Coherent.comp_codiag (up f))

end Cable

abbrev Reel.sig (r : Reel) : Sig r.L where
  toKnobs := r.knobs
  arity := inferInstance
