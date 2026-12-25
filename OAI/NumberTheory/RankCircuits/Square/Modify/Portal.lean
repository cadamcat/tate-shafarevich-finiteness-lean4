-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta
public import OAI.NumberTheory.RankCircuits.HX.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z X' Y' Z' : H.Obj}
  {s : Obs G}

/-- Span. For lattice changes `i` will be mono onto the lattice;
`j` epi. -/
structure Portal (X X' : H.Obj) where
  src : H.Obj
  i : src ⟶ₕ X
  j : src ⟶ₕ X'

/-- Law's output space, helper for declaring instances. -/
abbrev lawSpace (α : Type*) {S : Space} [Law α S] := S

namespace Portal

abbrev space {κH : HX.Sig G} (H : HX G κH) :=
  (lawSpace H.Obj).prod (H.zoneSpace.prod H.zoneSpace)


instance : Law (Portal X X') (space H) :=
  Law.pull (β := Σ S, (S ⟶ₕ X) × (S ⟶ₕ X')) (fun p => ⟨p.src,p.i,p.j⟩)

instance : AllLegal (Portal X X') :=
  ⟨fun p I => ⟨legal_all p.src I, legal_all p.i I, legal_all p.j I⟩⟩

theorem legal_mk : Legal (@mk G _ H) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj H), Plot (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj H), Plot (α := fun i => HX.Obj H)
    (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj H), Plot (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn)
    (Space.prod H.zoneSpace H.zoneSpace)) x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → x_2 i ⟶ₕ x i), Plot (α := fun i => x_2 i ⟶ₕ x i) (S := H.zoneSpace) x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → x_2 i ⟶ₕ x_1 i), Plot (α := fun i => x_2 i ⟶ₕ x_1 i)
    (S := H.zoneSpace) x_4 → Plot (α := fun i => Portal (x i) (x_1 i)) (S := space H) fun i => { src := x_2 i, i := x_3 i, j := x_4 i } from fun I => plot_fun (α := fun i => HX.Obj H) (β := fun i x =>
    {X' : HX.Obj H} → (src : HX.Obj H) → (src ⟶ₕ x) → (src ⟶ₕ X') → Portal x X') fun J r x a => plot_fun (α := fun i => HX.Obj H) (β := fun i x_1 => (src : HX.Obj H) → (src ⟶ₕ x i) → (src ⟶ₕ x_1) → Portal (x i) x_1) fun J_1 r x_1 a =>
    plot_fun (α := fun i => HX.Obj H) (β := fun i x_2 => (x_2 ⟶ₕ x (ieval r i)) → (x_2 ⟶ₕ x_1 i) → Portal (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a => plot_fun (α := fun i => x_2 i ⟶ₕ x (ieval r (ieval r_1 i))) (β := fun i x_3 =>
    (x_2 i ⟶ₕ x_1 (ieval r_1 i)) → Portal (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i))) fun J_3 r_2 x_3 a => plot_fun (α := fun i => x_2 (ieval r_2 i) ⟶ₕ x_1 (ieval r_1 (ieval r_2 i))) (β := fun i x_4 => Portal (x (ieval r (ieval r_1
    (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i)))) fun J_4 r_3 x_4 a => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn)
    (Space.prod H.zoneSpace H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_3) => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := fun
    (j : NSA.Obj.El ↑J_2) => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex
    (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := x) ‹Plot (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) x› r : Plot
    (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) fun j => x (ieval r j)) r_1 : Plot (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace))
    fun j => x (ieval r (ieval r_1 j))) r_2 : Plot (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_3) => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => HX.Obj H)
    (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn)
    (Space.prod H.zoneSpace H.zoneSpace)) (x := x_1) ‹Plot (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) x_1› r_1 : Plot (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn)
    (Space.prod H.zoneSpace H.zoneSpace)) fun j => x_1 (ieval r_1 j)) r_2 : Plot (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) fun j => x_1 (ieval r_1 (ieval r_2 j))) r_3) (fun j => x_2
    (ieval r_2 (ieval r_3 j))) (Plot.reindex (α := fun j => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_3) => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => HX.Obj H)
    (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) (x := x_2) ‹Plot (α := fun i => HX.Obj H) (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) x_2› r_2 : Plot (α := fun j => HX.Obj H)
    (S := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)) fun j => x_2 (ieval r_2 j)) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex (α := fun i => x_2 (ieval r_2 i) ⟶ₕ x (ieval r (ieval r_1 (ieval r_2 i))))
    (S := H.zoneSpace) (x := x_3) ‹Plot (α := fun i => x_2 (ieval r_2 i) ⟶ₕ x (ieval r (ieval r_1 (ieval r_2 i)))) (S := H.zoneSpace) x_3› r_3) x_4 ‹Plot (α := fun i => x_2 (ieval r_2 (ieval r_3 i)) ⟶ₕ x_1 (ieval r_1 (ieval r_2
    (ieval r_3 i)))) (S := H.zoneSpace) x_4›
  refine fun I X hX X' hX' S hS i hi j hj => (?_ : Plot (α := fun i => Portal (X i) (X' i)) (S := space H) fun i_1 => { src := S i_1, i := i i_1, j := j i_1 })
  exact ⟨hS,hi,hj⟩

theorem legal_src : Legal (@src G _ H) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj H), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Portal (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).src from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X hX X' hX' P hP => (?_ : Plot fun i => (P i).src)
  exact hP.1

theorem legal_i : Legal (@i G _ H) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj H), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Portal (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).i from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X hX X' hX' P hP => (?_ : Plot fun i => (P i).i)
  exact hP.2.1

theorem legal_j : Legal (@j G _ H) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj H), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Portal (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).j from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I X hX X' hX' P hP => (?_ : Plot fun i => (P i).j)
  exact hP.2.2

variable (P : Portal X X')

abbrev lattice := P.i.range
def cross (U : X.Sub) := U ⊓ P.lattice
def send (U : X.Sub) := P.j.image (P.i.preimage U)

theorem legal_lattice : Legal (@lattice G _ H) := by unfold lattice; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Hom.legal_range J_2) (Plot.app (Plot.app
                                                       (Plot.app (legal_src J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                       (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_i J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
theorem legal_cross : Legal (@cross G _ H) := by unfold cross; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3)
                                                   (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)
                                                   (Plot.app (Plot.app (Plot.app (legal_lattice J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))
theorem legal_send : Legal (@send G _ H) := by unfold send; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                 (Hom.legal_image J_3) (Plot.app (Plot.app (Plot.app (legal_src J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_j J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app
  (Hom.legal_preimage J_3) (Plot.app (Plot.app (Plot.app (legal_src J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_i J_3)
  (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)

/-- Pair across span. -/
def Sees (x : X.El s) (x' : X'.El s) := ∃ z, P.i z = x ∧ P.j z = x'

theorem mem_send {U : X.Sub} {x' : X'.El s} :
    x' ∈ₕ P.send U ↔ ∃ x, x ∈ₕ U ∧ P.Sees x x' := by
  simp [send,Sees,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem mem_lattice {x : X.El s} :
    x ∈ₕ P.lattice ↔ ∃ x', P.Sees x x' := by
  simp [lattice,Sees,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem send_mono : Monotone P.send := by
  intro U V h
  exact P.j.image_mono (P.i.preimage_mono h)

theorem send_cross (U : X.Sub) : P.send (P.cross U) = P.send U := by
  unfold send
  congr 1
  ext x
  simp [cross,lattice]

theorem send_top (h : P.j.Surjective) : P.send ⊤ = ⊤ := by
  simp [send,h.range]

theorem zero : P.Sees (0 : X.El s) 0 := ⟨0, by simp⟩

def Maps (Q : Portal Y Y') (f : X ⟶ₕ Y) (f' : X' ⟶ₕ Y') :=
  ∀ ⦃x : X.El ⊤⦄ ⦃x' : X'.El ⊤⦄, P.Sees x x' → Q.Sees (f x) (f' x')

theorem maps_id : P.Maps P (Hom.id _) (Hom.id _) := by simp [Maps]
theorem maps_zero (Q : Portal Y Y') : P.Maps Q 0 0 := by simp [Maps,Q.zero]

variable {P}

namespace Sees
variable {x y : X.El s} {x' y' : X'.El s}

theorem lattice (h : P.Sees x x') : x ∈ₕ P.lattice :=
  P.mem_lattice.mpr ⟨_,h⟩

theorem send (h : P.Sees x x') {U : X.Sub} (hx : x ∈ₕ U) : x' ∈ₕ P.send U :=
  P.mem_send.mpr ⟨_,hx,h⟩

theorem add (hx : P.Sees x x') (hy : P.Sees y y') :
    P.Sees (x+y) (x'+y') := by
  obtain ⟨z,rfl,rfl⟩ := hx
  obtain ⟨w,rfl,rfl⟩ := hy
  exact ⟨z+w, by simp⟩

theorem neg (hx : P.Sees x x') : P.Sees (-x) (-x') := by
  obtain ⟨z,rfl,rfl⟩ := hx
  exact ⟨-z, by simp⟩

theorem unique (hx : P.Sees x x') (hi : P.i.Injective) (hy : P.Sees x y') : x' = y' := by
  obtain ⟨z,rfl,rfl⟩ := hx
  obtain ⟨w,e,rfl⟩ := hy
  rw [hi e]

end Sees

namespace Maps

variable {Q : Portal Y Y'} {R : Portal Z Z'}
  {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem add (hf : P.Maps Q f f') {g g'} (hg : P.Maps Q g g') :
    P.Maps Q (f+g) (f'+g') := by
  intro x x' h
  simpa using (hf h).add (hg h)

theorem neg (hf : P.Maps Q f f') : P.Maps Q (-f) (-f') := by
  intro x x' h
  simpa using (hf h).neg

theorem comp {g g'} (hg : Q.Maps R g g') (hf : P.Maps Q f f') :
    P.Maps R (g.comp f) (g'.comp f') := by
  intro x x' h
  simpa using hg (hf h)

theorem image (hf : P.Maps Q f f') {U : X.Sub} {V : Y.Sub}
    (h : f.image U ≤ V) :
    f'.image (P.send U) ≤ Q.send V := by
  rw [Hom.image_le_iff]
  intro x' hx
  obtain ⟨x,hx,e⟩ := P.mem_send.mp hx
  exact (hf e).send (Hom.map_mem h hx)

theorem lattice (hf : P.Maps Q f f') :
    f.image P.lattice ≤ Q.lattice := by
  rw [Hom.image_le_iff]
  intro x hx
  obtain ⟨x',e⟩ := P.mem_lattice.mp hx
  exact (hf e).lattice

theorem send_image (hf : P.Maps Q f f') (hi : Q.i.Injective)
    (U : X.Sub) (hu : U ≤ P.lattice) :
    Q.send (f.image U) = f'.image (P.send U) := by
  apply le_antisymm _ (hf.image le_rfl)
  rw [Sub.le_iff]
  intro y' hy'
  obtain ⟨y,hy,e⟩ := Q.mem_send.mp hy'
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
  obtain ⟨x',e'⟩ := P.mem_lattice.mp (hu hx)
  exact Hom.mem_image.mpr ⟨x',e'.send hx,(hf e').unique hi e⟩

end Maps

variable (P)

theorem leak_send (U V : X.Sub) : (P.send U).leak (P.send V) ≤ U.leak V :=
  (P.j.leak_image_le ..).trans (P.i.leak_preimage_le ..)

theorem send_sup (U V : X.Sub) (hu : U ≤ P.lattice) :
    P.send (U ⊔ V) = P.send U ⊔ P.send V := by
  refine le_antisymm ?_ (sup_le (P.send_mono le_sup_left) (P.send_mono le_sup_right))
  intro s x' hx'
  obtain ⟨x,hx,e⟩ := P.mem_send.mp hx'
  obtain ⟨u,hu',v,hv,rfl⟩ := Sub.mem_sup.mp hx
  obtain ⟨u',e'⟩ := P.mem_lattice.mp (hu hu')
  have k := e'.neg.add e
  rw [neg_add_cancel_left] at k
  exact Sub.mem_sup.mpr ⟨_,e'.send hu',_,k.send hv,by simp⟩

theorem image_preimage (U : X.Sub) :
    P.i.image (P.i.preimage U) = P.cross U := by
  rw [P.i.image_preimage, inf_comm]; rfl

theorem dim_send (hi : P.i.Injective) (U : X.Sub) :
    (P.send U).dim = (P.cross U).leak (P.i.image P.j.ker) := by
  rw [send,← Sub.leak_bot,P.j.leak_image,
    ← P.image_preimage,P.i.leak_image,hi.preimage_image]; rfl

theorem leak_send_eq (U V : X.Sub) (hv : P.i.image P.j.ker ≤ V) :
    (P.send U).leak (P.send V) = (P.cross U).leak V := by
  rw [send,send,P.j.leak_image,P.j.preimage_image,
    ← P.image_preimage,P.i.leak_image]
  rw [sup_eq_right.mpr (Hom.image_le.mp hv)]

variable {P} {Q : Portal Y Y'} {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Maps.pass (hf : P.Maps Q f f') (hi : Q.i.Injective)
    (U : X.Sub) (V : Y.Sub) :
    Q.send (f.pass (P.cross U) (Q.cross V)) = f'.pass (P.send U) (Q.send V) := by
  unfold Hom.pass
  rw [Q.send_sup _ _ ((f.image_mono (show P.cross U ≤ P.lattice from inf_le_right)).trans hf.lattice),
    hf.send_image hi (P.cross U) inf_le_right, send_cross, send_cross]

theorem Maps.cross_stop (hf : P.Maps Q f f')
    (U : X.Sub) (V : Y.Sub) :
    P.cross (f.stop U V) = f.stop (P.cross U) (Q.cross V) := by
  ext x
  simp [cross]
  exact ⟨fun ⟨⟨hx,hv⟩,hp⟩ => ⟨⟨hx,hp⟩,hv,Hom.map_mem hf.lattice hp⟩,
    fun ⟨⟨hx,hp⟩,hv,_⟩ => ⟨⟨hx,hv⟩,hp⟩⟩

/-- Change in the two deficits on restricting to lattices and
projecting across portals. -/
theorem Maps.grade (hf : P.Maps Q f f') (hi : Q.i.Injective)
    (U K : X.Sub) (V Z : Y.Sub) (hz : f.pass U V ≤ Z) :
    (P.cross U).dim + (Q.cross V).dim +
      (Q.send Z).leak (f'.pass (P.send U) (Q.send V)) ≤
    (P.cross K).dim + (Q.cross Z).dim + (f.stop U V).leak K := by
  have hpass : f.pass (P.cross U) (Q.cross V) ≤ Q.cross Z := by
    refine le_inf ((f.pass_mono inf_le_left inf_le_left).trans hz) ?_
    exact sup_le ((f.image_mono inf_le_right).trans hf.lattice) inf_le_right
  have hp := Q.leak_send (Q.cross Z) (f.pass (P.cross U) (Q.cross V))
  rw [Q.send_cross,hf.pass hi] at hp
  have e : (Q.cross Z).leak (f.pass (P.cross U) (Q.cross V)) =
      (Q.cross Z).dim - (f.pass (P.cross U) (Q.cross V)).dim := by
    rw [Sub.leak, inf_of_le_right hpass]
  have hst : (P.cross (f.stop U V)).leak (P.cross K) ≤ (f.stop U V).leak K := by
    simpa [cross] using (f.stop U V).leak_inf_le P.lattice K P.lattice
  rw [hf.cross_stop] at hst
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := cross P U
   let q3 := cross Q V
   let q4 := Sub.leak (send Q Z) (Hom.pass f' (send P U) (send Q V))
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   have q7 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.leak (Hom.stop f U V) K)
   let q8 := Hom.stop f q2 q3
   let q9 := Sub.leak q8 (cross P K)
   let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Scale.R G) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q9) q11
   let q13 := Cash.Proof.pre (Sub.leak (Hom.stop f U V) K) 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q15 := @Cash.Proof.aj (Scale.R G) q6 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q16 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q12 q15) hst
   have q17 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim (cross P K))
   have q18 := Cash.Proof.normAdd _ _ _ _ _ q17 (@Cash.Proof.normAtom (Scale.R G) q6 q9) (@Cash.Proof.ajs _ _ _ _)
   let q19 := Cash.Proof.pre (Sub.dim q8) 1 Cash.Proof.eps
   have q20 := @Cash.Proof.cLeaf (Scale.R G) q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q8)) q20
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q23 := Cash.Proof.pre (Sub.dim (cross P K)) 1 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q26 := @Cash.Proof.ajs (Scale.R G) q6 (Cash.Proof.node q22 q24) q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q21 q26) (@Sub.dim_le_add_leak G κH H X q8 (cross P K))
   have q28 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim (cross Q Z))
   have q29 := Cash.Proof.normAdd _ _ _ _ _ q17 q28 (@Cash.Proof.ajs _ _ q24 _)
   let q30 := Cash.Proof.pre (Sub.dim (cross Q Z)) 1 Cash.Proof.eps
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q32 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.node q14 q31) q24
   have q33 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q6 q31 q14) q32
   have q34 := @Cash.Proof.cLeaf (Scale.R G) q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @Cash.Proof.cLeaf (Scale.R G) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf (Scale.R G) q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q37 q34 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q39 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q29 q7 q33) q38
   have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q2)) (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q3)) (@Cash.Proof.aj _ _ _ _)
   let q41 := Cash.Proof.pre (Sub.dim q2) 1 Cash.Proof.eps
   let q42 := Cash.Proof.pre (Sub.dim q3) 1 Cash.Proof.eps
   let q43 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
   let q44 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   have q46 := Cash.Proof.normAdd _ _ _ _ _ q40 (@Cash.Proof.normAtom (Scale.R G) q6 q4) (@Cash.Proof.ajs (Scale.R G) q6 q43 q45)
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q49 := Cash.Proof.node q45 q47
   have q50 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q6 q45 q47) (@Cash.Proof.aj (Scale.R G) q6 q48 q49)
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   let q52 := Cash.Proof.node q51 q43
   have q53 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.node q48 q49) q52
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q50 (@Cash.Proof.ajs (Scale.R G) q6 q43 q51) q53
   let q56 := Cash.Proof.node q25 q45
   have q57 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q6 q25 q45) (@Cash.Proof.aj (Scale.R G) q6 q56 q47)
   let q58 := Cash.Proof.node q56 q47
   have q59 := Cash.Proof.right1 _ _ _ _ _ q57 (@Cash.Proof.aj (Scale.R G) q6 q48 q58)
   have q60 := @Cash.Proof.right0 (Scale.R G) _ q51 q43 q24 Cash.Proof.z q43 q34 (@Cash.Proof.azl (Scale.R G) q6 q43)
   let q61 := Cash.Proof.node q22 q43
   have q62 := @Cash.Proof.left1 (Scale.R G) _ q22 q24 q52 q43 q61 q60 (@Cash.Proof.aj (Scale.R G) q6 q22 q43)
   let q63 := Cash.Proof.node q48 q58
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q59 q62 (@Cash.Proof.aj (Scale.R G) q6 q63 q61)
   let q65 := Hom.pass f q2 q3
   have q66 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q65)
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q68 := Cash.Proof.pre (Sub.dim q65) 1 Cash.Proof.eps
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   have q70 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q8)) q66 (@Cash.Proof.aj (Scale.R G) q6 q67 q69)
   have q71 := @Cash.Proof.cLeaf (Scale.R G) q6 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   have q73 := @Cash.Proof.both (Scale.R G) _ q67 q69 q25 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q20 q71 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q74 := @Cash.Proof.aj (Scale.R G) q6 q25 (Cash.Proof.node q72 q43)
   have q75 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q6 q43 q72) q74
   have q76 := Cash.Proof.normSub _ _ _ _ _ q40 (Cash.Proof.normNeg _ _ _ q70 q73) q75
   have q77 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q76 (@Hom.dim_stop_pass G κH H X Y f q2 q3)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q19) (@Eq.refl Bool true)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q68) (@Eq.refl Bool true)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q41) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q6 q42) rfl
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj _ _ _ _)
   let q83 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q79 q82 (@Cash.Proof.aj (Scale.R G) q6 q69 q83)
   have q85 := @Cash.Proof.aj (Scale.R G) q6 q67 (Cash.Proof.node q69 q83)
   have q86 := Cash.Proof.heqMul _ _ _ q77 (Cash.Proof.mulL _ _ _ _ _ _ q78 q84 q85)
   have q87 := Cash.Proof.normSub _ _ _ _ _ q28 (@Cash.Proof.normNeg _ _ _ q69 q72 q66 q71) (@Cash.Proof.aj (Scale.R G) q6 q31 q72)
   let q88 := Sub.leak (cross Q Z) q65
   let q89 := Cash.Proof.pre q88 1 Cash.Proof.eps
   have q90 := @Cash.Proof.cLeaf (Scale.R G) q6 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q88) q90
   let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q93 := @Cash.Proof.aj (Scale.R G) q6 q31 (Cash.Proof.node q72 q92)
   have q94 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q6 q72 q92) q93
   have q95 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q87 q91 q94) e
   have q96 := @Cash.Proof.cLeaf (Scale.R G) q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q98 := @Cash.Proof.normNeg (Scale.R G) _ q4 q45 q97 (@Cash.Proof.normAtom (Scale.R G) q6 q4) q96
   have q99 := @Cash.Proof.ajs (Scale.R G) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) q97
   have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q88) q98 q99
   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q100 hp
   have q102 := Cash.Proof.hadd _ _ _ _ _ q95 q101 (@Cash.Proof.both _ _ q31 _ q97 _ _ q72 _ (@Cash.Proof.ajs _ _ q31 q97) (@Cash.Proof.left1 _ _ q72 q92 _ _ q72 (@Cash.Proof.cLeaf _ _ q89 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr _ _ q72)) (@Cash.Proof.aj _ _ _ q72))
   have q103 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q86 q102 (@Cash.Proof.both _ _ q67 _ _ q72 _ q83 _ (@Cash.Proof.right0 _ _ q97 q31 q67 _ _ (@Cash.Proof.aj _ _ q67 q97) (@Cash.Proof.aj _ _ _ q31))
     (@Cash.Proof.left0 _ _ q69 q83 q72 _ q83 q71 (@Cash.Proof.azl _ _ q83)) (@Cash.Proof.aj _ _ _ q83))
   have q104 := @Cash.Proof.cLeaf (Scale.R G) q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := @Cash.Proof.both (Scale.R G) _ q25 q45 q67 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q96 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q106 := @Cash.Proof.cLeaf (Scale.R G) q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := @Cash.Proof.both (Scale.R G) _ q56 q47 (Cash.Proof.node q67 q97) q31 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q106 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q108 := Cash.Proof.left1 _ _ _ _ _ q107 (@Cash.Proof.azr (Scale.R G) q6 q48)
   have q109 := @Cash.Proof.cLeaf (Scale.R G) q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.cLeaf (Scale.R G) q6 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q112 := Cash.Proof.left1 _ _ _ _ _ q111 (@Cash.Proof.azr (Scale.R G) q6 q22)
   have q113 := @Cash.Proof.both (Scale.R G) _ q63 q61 (Cash.Proof.node (Cash.Proof.node q67 q97) q31) q83 q48 q22 (Cash.Proof.node q48 q22) q108 q112 (@Cash.Proof.aj (Scale.R G) q6 q48 q22)
   have q116 := fun (q1 : ¬Sub.dim q2 + Sub.dim q3 + q4 ≤ Sub.dim (cross P K) + Sub.dim (cross Q Z) + Sub.leak (Hom.stop f U V) K) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q39 q54)
     (@Cash.Proof.negLE _ _ _ _ q1) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q27 q55 q64) q103 q113 :); have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q114
     (@Cash.Proof.both _ _ q14 _ q48 q22 _ _ _ q35 (@Cash.Proof.cLeaf _ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q115 :)
   exact Classical.byContradiction q116)

end Portal
end OAI.NumberTheory.RankCircuits.Square
