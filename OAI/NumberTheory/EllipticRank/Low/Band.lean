-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Prod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj

variable {G : Scale} {K : Sig G} {C : HX G K} {A B : K.Wire}

structure Band (C : HX G K) (A : K.Wire) where
  n : C.Zone A
  d : C.Zone A
  le : d ≤ n

namespace Band

abbrev obj (X : Band C A) : C.Obj := ⟨A,X.n,X.d,X.le⟩

-- Legal via endpoints
instance : Law (Band C A) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull (fun X => (X.n,X.d))

instance : AllLegal (Band C A) := ⟨fun X => (show Legal (X.n,X.d) from by exact fun I => legal_auto (X.n, X.d) I)⟩

theorem legal_mk : Legal (@mk G K C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → K.Wire), Plot (α := fun i => K.Wire) (S := internalSpace Dyn) x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → C.Zone (x i)), Plot (α := fun i => C.Zone (x i))
    (S := C.zoneSpace) x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → C.Zone (x i)), Plot (α := fun i => C.Zone (x i)) (S := C.zoneSpace) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), x_2 i ≤ x_1 i), Plot (α := fun i => x_2 i ≤ x_1 i)
    (S := trivialSpace Unit) x_3 → Plot (α := fun i => Band C (x i)) (S := Space.prod C.zoneSpace C.zoneSpace) fun i => { n := x_1 i, d := x_2 i, le := x_3 i } from fun I => plot_fun (α := fun i => K.Wire) (β := fun i x =>
    (n d : C.Zone x) → d ≤ n → Band C x) fun J r x a => plot_fun (α := fun i => C.Zone (x i)) (β := fun i x_1 => (d : C.Zone (x i)) → d ≤ x_1 → Band C (x i)) fun J_1 r x_1 a => plot_fun (α := fun i => C.Zone (x (ieval r i)))
    (β := fun i x_2 => x_2 ≤ x_1 i → Band C (x (ieval r i))) fun J_2 r_1 x_2 a => plot_fun (α := fun i => x_2 i ≤ x_1 (ieval r_1 i)) (β := fun i x_3 => Band C (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r
    (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => K.Wire) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_2) => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j => K.Wire) (S := internalSpace Dyn) (x := fun
    (j : NSA.Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => K.Wire) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => K.Wire) (S := internalSpace Dyn) x› r : Plot (α := fun j => K.Wire) (S := internalSpace Dyn) fun j => x
    (ieval r j)) r_1 : Plot (α := fun j => K.Wire) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 j))) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => C.Zone (x (ieval r (ieval r_1 j))))
    (S := C.zoneSpace) (x := fun (j : NSA.Obj.El ↑J_2) => (x_1 (ieval r_1 j) : C.Zone (x (ieval r (ieval r_1 j))))) (Plot.reindex (α := fun i => C.Zone (x (ieval r i))) (S := C.zoneSpace) (x := x_1) ‹Plot (α := fun i => C.Zone (x
    (ieval r i))) (S := C.zoneSpace) x_1› r_1 : Plot (α := fun j => C.Zone (x (ieval r (ieval r_1 j)))) (S := C.zoneSpace) fun j => x_1 (ieval r_1 j)) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => C.Zone (x (ieval r
    (ieval r_1 i)))) (S := C.zoneSpace) (x := x_2) ‹Plot (α := fun i => C.Zone (x (ieval r (ieval r_1 i)))) (S := C.zoneSpace) x_2› r_2) x_3 ‹Plot (α := fun i => LE.le (α := C.Zone (x (ieval r (ieval r_1 (ieval r_2 i))))) (x_2
    (ieval r_2 i)) (x_1 (ieval r_1 (ieval r_2 i)))) (S := trivialSpace Unit) x_3›
  refine fun I a ha n hn d hd e he => (?_ : Plot (α := fun i => Band C (a i)) (S := Space.prod C.zoneSpace C.zoneSpace) fun i => { n := n i, d := d i, le := e i })
  exact ⟨hn,hd⟩

theorem legal_n : Legal (@n G K C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Band C (x i)), Plot x_1 → Plot fun i => (x_1 i).n from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I a ha X hX => (?_ : Plot fun i => (X i).n)
  exact hX.1

theorem legal_d : Legal (@d G K C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Band C (x i)), Plot x_1 → Plot fun i => (x_1 i).d from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I a ha X hX => (?_ : Plot fun i => (X i).d)
  exact hX.2

theorem legal_obj : Legal (@obj G K C) := by unfold obj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                               (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_n J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app
                                               (Plot.app (legal_d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun i => (x_1 i).le)

variable {X : Band C A} {U : C.Zone A}

def Has (X : Band C A) (U : C.Zone A) := X.d ≤ U ∧ U ≤ X.n

abbrev box (h : X.Has U) : X.obj.Sub := ⟨U,h.1,h.2⟩

theorem zone_hull (h : X.Has U) : (X.obj.hull U).zone = U := by
  change (U ⊓ X.n) ⊔ X.d = U
  rw [inf_eq_left.mpr h.2,sup_eq_left.mpr h.1]

theorem prod_mono {Z : C.Zone A} {V W : C.Zone B} (k : U ≤ Z) (w : V ≤ W) :
    U.prod V ≤ Z.prod W := by
  intro s p h; obtain ⟨a,b⟩ := Zone.mem_prod.mp h; exact Zone.mem_prod.mpr ⟨k a,w b⟩

abbrev product (X : Band C A) (Y : Band C B) : Band C (Knobs.prod A B) :=
  ⟨X.n.prod Y.n,X.d.prod Y.d,prod_mono X.le Y.le⟩

abbrev sub (X : Band C A) (U : X.obj.Sub) : Band C A := ⟨U.zone,X.d,U.lo⟩
abbrev quo (X : Band C A) (U : X.obj.Sub) : Band C A := ⟨X.n,U.zone,U.hi⟩

theorem legal_sub : Legal (@sub G K C) := by unfold sub; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → K.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                               (x_1 : (j : NSA.Obj.El ↑J_1) → Band C (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Obj.Sub (obj (x_1
                                               (ieval r_1 j)))) (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.app (legal_obj J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                               (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›))
                                               (Plot.app (Plot.app (legal_d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                               (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
  (fun {G : Scale} {K : Sig G} {C : HX G K} {A : K.Wire} (X : Band C A) (U : Obj.Sub (obj X)) => U.lo) (x_1 (ieval r_1 i)) (x_2 i))
theorem legal_quo : Legal (@quo G K C) := by unfold quo; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → K.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                               (x_1 : (j : NSA.Obj.El ↑J_1) → Band C (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Obj.Sub (obj (x_1
                                               (ieval r_1 j)))) (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_n J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                               (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.app (legal_obj J_2)
                                               (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                               (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {G : Scale} {K : Sig G} {C : HX G K} {A : K.Wire} (X : Band C A) (U : Obj.Sub
  (obj X)) => U.hi) (x_1 (ieval r_1 i)) (x_2 i))

end Band
