-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Portal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {A B D : κC.Wire} {X Y Z : C.Obj}

namespace Yard

/-- Object on a prescribed wire -/
structure Gate {κC : HX.Sig G} (C : HX G κC) (A : κC.Wire) where
  num : C.Zone A
  den : C.Zone A
  le : den ≤ num

namespace Gate

abbrev obj (s : Gate C A) : C.Obj := ⟨A,s.num,s.den,s.le⟩
abbrev ofObj (X : C.Obj) : Gate C X.wire := ⟨X.num,X.den,X.le⟩

instance : Law (Gate C A) (lawSpace C.Obj) := Law.pull obj
instance : AllLegal (Gate C A) := ⟨fun s => legal_all s.obj⟩

theorem legal_obj : Legal (@obj G _ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → κC.Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Gate C (x i)), Plot x_1 → Plot fun i => obj (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I A hA s hs => (?_ : Plot fun i => obj (s i))
  exact hs

theorem legal_ofObj : Legal (@ofObj G _ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → Plot fun i => ofObj (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I A hA => (?_ : Plot fun i => ofObj (A i))
  exact hA

end Gate

/-- Presentation from an external wire. -/
structure Stage (A : κC.Wire) (X : C.Obj) where
  gate : Gate C A
  proj : gate.obj ⟶ₕ X

namespace Stage

variable (s : Stage A X)

abbrev space {κC : HX.Sig G} (C : HX G κC) := (lawSpace C.Obj).prod C.zoneSpace
instance : Law (Stage A X) (space C) :=
  Law.pull (β := Σ g : Gate C A, g.obj ⟶ₕ X) (fun s => ⟨s.gate,s.proj⟩)
instance : AllLegal (Stage A X) :=
  ⟨fun s I => ⟨legal_all s.gate I,legal_all s.proj I⟩⟩

theorem legal_mk : Legal (@mk G _ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → κC.Wire), Plot (α := fun i => κC.Wire) (S := internalSpace Dyn) x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn)
    (Space.prod C.zoneSpace C.zoneSpace)) x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Gate C (x i)), Plot (α := fun i => Gate C (x i)) (S := lawSpace (HX.Obj C)) x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Gate.obj (x_2 i) ⟶ₕ x_1 i), Plot (α := fun i =>
    Gate.obj (x_2 i) ⟶ₕ x_1 i) (S := C.zoneSpace) x_3 → Plot (α := fun i => Stage (x i) (x_1 i)) (S := space C) fun i => { gate := x_2 i, proj := x_3 i } from fun I => plot_fun (α := fun i => κC.Wire) (β := fun i x =>
    {X : HX.Obj C} → (gate : Gate C x) → (Gate.obj gate ⟶ₕ X) → Stage x X) fun J r x a => plot_fun (α := fun i => HX.Obj C) (β := fun i x_1 => (gate : Gate C (x i)) → (Gate.obj gate ⟶ₕ x_1) → Stage (x i) x_1) fun J_1 r x_1 a => plot_fun
    (α := fun i => Gate C (x (ieval r i))) (β := fun i x_2 => (Gate.obj x_2 ⟶ₕ x_1 i) → Stage (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a => plot_fun (α := fun i => Gate.obj (x_2 i) ⟶ₕ x_1 (ieval r_1 i)) (β := fun i x_3 => Stage (x (ieval r
    (ieval r_1 i))) (x_1 (ieval r_1 i))) fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun j => κC.Wire) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_2) => x (ieval r
    (ieval r_1 j))) (Plot.reindex (α := fun j => κC.Wire) (S := internalSpace Dyn) (x := fun (j : NSA.Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => κC.Wire) (S := internalSpace Dyn) (x := x) ‹Plot (α := fun i => κC.Wire)
    (S := internalSpace Dyn) x› r : Plot (α := fun j => κC.Wire) (S := internalSpace Dyn) fun j => x (ieval r j)) r_1 : Plot (α := fun j => κC.Wire) (S := internalSpace Dyn) fun j => x (ieval r (ieval r_1 j))) r_2) (fun j => x_1 (ieval r_1
    (ieval r_2 j))) (Plot.reindex (α := fun j => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (x := fun (j : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => HX.Obj C)
    (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (x := x_1) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x_1› r_1 : Plot (α := fun j => HX.Obj C)
    (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) fun j => x_1 (ieval r_1 j)) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => Gate C (x (ieval r (ieval r_1 i)))) (S := lawSpace (HX.Obj C))
    (x := x_2) ‹Plot (α := fun i => Gate C (x (ieval r (ieval r_1 i)))) (S := lawSpace (HX.Obj C)) x_2› r_2) x_3 ‹Plot (α := fun i => Gate.obj (A := x (ieval r (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i)) ⟶ₕ x_1 (ieval r_1
    (ieval r_2 i))) (S := C.zoneSpace) x_3›
  refine fun I A hA X hX g hg p hp => (?_ : Plot (α := fun i => Stage (A i) (X i)) (S := space C) fun i => { gate := g i, proj := p i })
  exact ⟨hg,hp⟩
theorem legal_gate : Legal (@gate G _ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → κC.Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Stage (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).gate from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA X hX t ht => (?_ : Plot fun i => (t i).gate)
  exact ht.1
theorem legal_proj : Legal (@proj G _ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → κC.Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Stage (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).proj from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I A hA X hX t ht => (?_ : Plot fun i => (t i).proj)
  exact ht.2

abbrev src : C.Obj := s.gate.obj
abbrev Good : Prop := s.proj.Surjective
abbrev ofProj (X : C.Obj) {Y : C.Obj} (f : X ⟶ₕ Y) : Stage X.wire Y :=
  ⟨.ofObj X,f⟩

def pull (U : X.Sub) : C.Zone A := (s.proj.preimage U).zone
def send (R : C.Zone A) : X.Sub := s.proj.image (s.src.hull R)

theorem legal_src : Legal (@src G _ C) := by unfold src; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Gate.legal_obj J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                               (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_gate J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
theorem legal_ofProj : Legal (@ofProj G _ C) := by unfold ofProj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app
                                                     (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                                     (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Gate.legal_ofObj J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                     (legal_ieval_const r_1 J_2) (plot_id J_2)))))) ‹Plot x_2›
theorem legal_pull : Legal (@pull G _ C) := by unfold pull; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Sub.legal_zone J_3) (Plot.app
                                                 (Plot.app (Gate.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                 (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_gate J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.app (Plot.app
  (Gate.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_gate J_3)
  (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_proj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)
theorem legal_send : Legal (@send G _ C) := by unfold send; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                 (Hom.legal_image J_3) (Plot.app (Plot.app (Gate.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_gate J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                                                 (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_proj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                 (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
  (Plot.app (legal_hull J_3) (Plot.app (Plot.app (Plot.app (legal_src J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) ‹Plot x_3›)

theorem pull_top : s.pull ⊤ = s.src.num := by simp [pull]
theorem pull_bot : s.pull ⊥ = s.proj.ker.zone := rfl

theorem pull_mono : Monotone s.pull := fun _ _ h => Sub.zone_le.mpr (s.proj.preimage_mono h)

theorem pull_send {R : C.Zone A} (hl : s.pull ⊥ ≤ R) (hu : R ≤ s.pull ⊤) :
    s.pull (s.send R) = R := by
  rw [s.pull_top] at hu
  rw [s.pull_bot] at hl
  rw [pull,send,Hom.preimage_image,Sub.zone_sup]
  change _ ⊔ (R ⊓ s.src.num ⊔ s.src.den) = _
  rw [inf_of_le_left hu, sup_of_le_left (s.proj.ker.lo.trans hl),sup_of_le_right hl]

variable {s}
namespace Good

theorem le (h : s.Good) {U V} (hu : s.pull U ≤ s.pull V) : U ≤ V := by
  rw [← h.image_preimage U, ← h.image_preimage V]
  exact s.proj.image_mono (Sub.zone_le.mp hu)

theorem inj (h : s.Good) : Function.Injective s.pull :=
  fun _ _ e => le_antisymm (h.le e.le) (h.le e.ge)

theorem dim (h : s.Good) (U : X.Sub) :
    (s.pull U).dim - (s.pull ⊥).dim = U.dim := by
  have e : (s.pull U).leak (s.pull ⊥) = U.leak ⊥ := by
    unfold pull; rw [Sub.leak_zone, h.leak_preimage]
  rwa [Zone.leak,inf_of_le_right (s.pull_mono bot_le),Sub.leak_bot] at e

end Good

/-- Compatible external lift. -/
structure Maps (s : Stage A X) (t : Stage B Y) (F : κC.Arr A B) (f : X ⟶ₕ Y) : Prop where
  desc : Descends s.src t.src F
  square : t.proj.comp desc.hom = f.comp s.proj

variable {t : Stage B Y} {v : Stage D Z} {F : κC.Arr A B} {f : X ⟶ₕ Y}

theorem maps_id (s : Stage A X) : s.Maps s (Knobs.id A) (Hom.id X) :=
  ⟨.id _,by rw [← Hom.id]; ext; simp⟩

theorem maps_zero (s : Stage A X) (t : Stage B Y) : s.Maps t 0 0 :=
  ⟨.zero .., by change t.proj.comp 0 = _; ext; simp⟩

namespace Maps

theorem eval (h : s.Maps t F f) {o} (x : s.src.El o) :
    t.proj (h.desc.hom x) = f (s.proj x) := by simpa using Hom.congr h.square x

theorem add (h : s.Maps t F f) {P g} (k : s.Maps t P g) :
    s.Maps t (F+P) (f+g) := by
  refine ⟨h.desc.add k.desc, ?_⟩
  ext x
  simp [← h.eval x, ← k.eval x, ← Hom.apply_add]
  congr 1
  induction x using El.ind
  rw [Descends.hom_view,Descends.hom_view,Descends.hom_view,add_view,view_eq,act_add_map]
  simp

theorem neg (h : s.Maps t F f) : s.Maps t (-F) (-f) := by
  refine ⟨h.desc.neg, ?_⟩
  ext x
  rw [Hom.comp_apply, Hom.comp_apply, Hom.neg_apply, ← h.eval x, ← Hom.apply_neg]
  congr 1
  induction x using El.ind
  rw [Descends.hom_view,Descends.hom_view,neg_view,view_eq]
  simp

theorem comp {P g} (k : t.Maps v P g) (h : s.Maps t F f) :
    s.Maps v (P.comp F) (g.comp f) := by
  refine ⟨k.desc.comp h.desc, ?_⟩
  ext x
  rw [Hom.comp_apply, Descends.hom_apply, k.desc.comp_act h.desc,
    ← Descends.hom_apply, ← Descends.hom_apply, k.eval,h.eval]
  simp

theorem stop (h : s.Maps t F f) (U : X.Sub) (V : Y.Sub) :
    s.pull (f.stop U V) = (s.pull U).whereIn F (t.pull V) := by
  have e : s.proj.preimage (f.stop U V) =
      s.proj.preimage U ⊓ h.desc.hom.preimage (t.proj.preimage V) := by
    ext; simp [h.eval]
  unfold pull
  rw [e,Sub.zone_inf, h.desc.zone_preimage]
  ext x
  simp only [Zone.mem_inf,Zone.mem_whereIn]
  exact ⟨fun ⟨u,_,v⟩ => ⟨u,v⟩, fun ⟨u,v⟩ => ⟨u,(s.proj.preimage U).hi u,v⟩⟩

theorem leak (h : s.Maps t F f) (hs : s.Good) (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = ((s.pull U).image F).leak (t.pull V) := by
  rw [f.leak_image]
  change U.dim - (f.stop U V).dim = _
  rw [← hs.dim, ← hs.dim (f.stop U V), h.stop, Zone.dim_whereIn]
  ring

theorem carries (h : s.Maps t F f) (hs : s.Good) (U : X.Sub) (V : Y.Sub) :
    (s.pull U).image F ≤ t.pull V ↔ f.image U ≤ V := by
  rw [← Zone.leak_eq_zero, ← Sub.leak_eq_zero, h.leak hs]

theorem pass (h : s.Maps t F f) (hs : s.Good) (ht : t.Good) (U : X.Sub) (V : Y.Sub) :
    t.pull (f.pass U V) = (s.pull U).image F ⊔ t.pull V := by
  symm
  apply Zone.eq_of_le_of_dim_ge
  · exact sup_le ((h.carries hs ..).mpr le_sup_left) (t.pull_mono le_sup_right)
  · have e := h.leak hs U V
    rw [Sub.leak_eq, Zone.leak_eq] at e
    change (f.pass U V).dim - _ = _ at e
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Zone.dim (pull t (Hom.pass f U V))
     let q3 := Zone.dim (Zone.image (pull s U) F ⊔ pull t V)
     have q4 := @Scale.instIsStrictOrderedRingR G
     let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
     have q6 := @Cash.Proof.normAtom (Scale.R G) q5 (Zone.dim (pull t V))
     have q7 := @Cash.Proof.normAtom (Scale.R G) q5 (Zone.dim (pull t ⊥))
     let q8 := Cash.Proof.pre (Zone.dim (pull t ⊥)) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf (Scale.R G) q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q10 := Cash.Proof.pre (Zone.dim (pull t V)) 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q13 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q7 q9) (@Cash.Proof.aj (Scale.R G) q5 q11 q12)
     have q14 := @Cash.Proof.cLeaf (Scale.R G) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := @Cash.Proof.cLeaf (Scale.R G) q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim V)) (Cash.Proof.normNeg _ _ _ q13 q16) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q18 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 (Good.dim ht V)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q10) rfl
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q8) rfl
     let q21 := Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q21) rfl
     have q23 := @Cash.Proof.aj (Scale.R G) q5 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
     have q24 := @Cash.Proof.aj (Scale.R G) q5 q11 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21))
     have q25 := Cash.Proof.mulL _ _ _ _ _ _ q19 (Cash.Proof.mulL _ _ _ _ _ _ q20 q22 q23) q24
     have q26 := @Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim (Hom.pass f U V))
     have q27 := @Cash.Proof.cLeaf (Scale.R G) q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (Sub.dim V)) q27
     have q29 := Cash.Proof.normSub _ _ _ _ _ q26 q28 (@Cash.Proof.aj _ _ _ _)
     let q30 := Cash.Proof.pre (Sub.dim (Hom.pass f U V)) 1 Cash.Proof.eps
     have q31 := @Cash.Proof.cLeaf (Scale.R G) q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := @Cash.Proof.cLeaf (Scale.R G) q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
     let q34 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 q3) (Cash.Proof.normNeg _ _ _ q6 q14) (@Cash.Proof.ajs (Scale.R G) q5 q35 q36)
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     have q40 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q36 q39) (Cash.Proof.node q35 q38)
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q5 q36 q39) (@Cash.Proof.aj (Scale.R G) q5 q35 q38) q40
     have q42 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q29 q33) q41
     have q43 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 e
     have q44 := @Cash.Proof.cLeaf (Scale.R G) q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q45 := @Cash.Proof.normNeg (Scale.R G) _ q3 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (@Cash.Proof.normAtom (Scale.R G) q5 q3) q44
     let q46 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q47 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 q2) q45 q47
     have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 q2) (Cash.Proof.normNeg _ _ _ q7 q9) (@Cash.Proof.aj _ _ _ q12)
     have q52 := @Cash.Proof.cLeaf (Scale.R G) q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     have q55 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q12 q53 q54 Cash.Proof.z Cash.Proof.z Cash.Proof.z q52 q15 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
     let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     have q57 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.node q56 q53) q54
     have q58 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q5 q56 q53) q57
     have q59 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q51 q55) q58
     have q60 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q59 (Good.dim ht (Hom.pass f U V))
     have q61 := @Cash.Proof.cLeaf (Scale.R G) q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q61 q52 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
     have q63 := Cash.Proof.left1 _ _ _ _ _ q62 (@Cash.Proof.azr (Scale.R G) q5 q36)
     have q64 := @Cash.Proof.aj (Scale.R G) q5 q36 (Cash.Proof.node q54 q38)
     have q65 := Cash.Proof.both _ _ _ _ _ _ _ q63 (@Cash.Proof.ajs (Scale.R G) q5 q38 q54) q64
     have q68 := fun (q1 : ¬q2 ≤ q3) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (Cash.Proof.negLE _ _ _ q1) :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q43 q49 (@Cash.Proof.both _ _ _ _ _ _ _ q38 _
       (@Cash.Proof.left1 _ _ q36 q39 _ _ _ (@Cash.Proof.aj _ _ q39 _) (@Cash.Proof.aj _ _ q36 _)) (@Cash.Proof.left0 _ _ q35 q38 _ _ q38 q44 (@Cash.Proof.azl _ _ q38)) (@Cash.Proof.aj _ _ _ q38)) :);
       have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q50 q60 q65 :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q18 q25) q66 (@Cash.Proof.both _ _ q11 _ q36 _ _ _ _ q14
       (@Cash.Proof.both _ _ q12 _ q54 q38 _ _ _ q15 q32 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q67 :)
     exact Classical.byContradiction q68)

end Maps
end Stage
end Yard
end OAI.NumberTheory.RankCircuits.Square
