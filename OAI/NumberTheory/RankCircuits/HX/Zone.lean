-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Pin
public import OAI.NumberTheory.RankCircuits.HX.ObsOrder
public import OAI.NumberTheory.RankCircuits.HX.Simp

/-!
# Zones: basic operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

set_option quotPrecheck false in
scoped notation:50 x:51 " ∈ₕ " U:51 => (U).contains x

namespace Zone

def contains (U : C.Zone A) (x : C.Pin s A) : Prop := x ∈ C.repr s U

variable (U : C.Zone A) {x y : C.Pin s A}

@[simp] theorem zero_mem : (0 : C.Pin s A) ∈ₕ U := (C.repr s U).zero_mem

theorem add_mem (hx : x ∈ₕ U) (hy : y ∈ₕ U) : x + y ∈ₕ U := (C.repr s U).add_mem hx hy
theorem neg_mem (hx : x ∈ₕ U) : -x ∈ₕ U := (C.repr s U).neg_mem hx
theorem sub_mem (hx : x ∈ₕ U) (hy : y ∈ₕ U) : x - y ∈ₕ U := (C.repr s U).sub_mem hx hy

@[simp] theorem neg_mem_iff : -x ∈ₕ U ↔ x ∈ₕ U := (C.repr s U).neg_mem_iff


variable {U} {V : C.Zone A}

@[ext] theorem ext (h : ∀ x : C.Pin ⊤ A, x ∈ₕ U ↔ x ∈ₕ V) : U = V :=
  C.ext U V (SetLike.ext h)

instance : PartialOrder (C.Zone A) where
  le U V := ∀ ⦃s⦄ ⦃x : C.Pin s A⦄, x ∈ₕ U → x ∈ₕ V
  le_refl _ := fun _ _ => id
  le_trans _ _ _ h g := fun _ _ x => g (h x)
  le_antisymm _ _ h g := ext fun _ => ⟨fun x => h x, fun x => g x⟩

@[simp] theorem mem_botRaw : x ∈ₕ C.botZone A ↔ x = 0 := by
  simp [contains,C.repr_bot]

instance : OrderBot (C.Zone A) where
  bot := C.botZone A
  bot_le U := by
    intro s x hx
    rw [mem_botRaw.mp hx]
    simp

@[simp] theorem mem_bot : x ∈ₕ (⊥ : C.Zone A) ↔ x = 0 := mem_botRaw

/-- External image. -/
def image (U : C.Zone A) (f : kx.Arr A B) : C.Zone B := C.imageZone U f

/-- Cut a zone by an external equation. -/
def ker (U : C.Zone A) (f : kx.Arr A B) : C.Zone A := C.cutZone U f

def prod (U : C.Zone A) (V : C.Zone B) : C.Zone (Knobs.prod A B) :=
  C.prodZone U V

theorem mem_image {f : kx.Arr A B} {y : C.Pin s B} :
    y ∈ₕ U.image f ↔ ∃ x, x ∈ₕ U ∧ C.act f x = y := C.repr_image ..

@[simp] theorem mem_ker {f : kx.Arr A B} :
    x ∈ₕ U.ker f ↔ x ∈ₕ U ∧ C.act f x = 0 := C.repr_cut ..

@[simp] theorem mem_prod {V : C.Zone B} {z : C.Pin s (Knobs.prod A B)} :
    z ∈ₕ U.prod V ↔ z.fst ∈ₕ U ∧ z.snd ∈ₕ V := C.repr_prod ..

theorem legal_bot : Legal (fun A => (⊥ : C.Zone A)) := C.legal_botZone
theorem legal_image : Legal (@image G kx C) := C.legal_imageZone
theorem legal_ker : Legal (@ker G kx C) := C.legal_cutZone
theorem legal_prod : Legal (@prod G kx C) := C.legal_prodZone

instance : Min (C.Zone A) :=
  ⟨fun U V => ((U.prod V).ker (Knobs.sub _)).image (Knobs.fst ..)⟩
instance : Max (C.Zone A) :=
  ⟨fun U V => (U.prod V).image (Knobs.add _)⟩

@[simp] theorem mem_inf : x ∈ₕ U ⊓ V ↔ x ∈ₕ U ∧ x ∈ₕ V := by
  change x ∈ₕ ((U.prod V).ker (Knobs.sub _)).image (Knobs.fst ..) ↔ _
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, Pin.exists_pair, sub_eq_zero]

theorem mem_sup :
    x ∈ₕ U ⊔ V ↔ ∃ y, y ∈ₕ U ∧ ∃ z, z ∈ₕ V ∧ y + z = x := by
  change x ∈ₕ (U.prod V).image (Knobs.add _) ↔ _
  simp [_root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, Pin.exists_pair, and_assoc]

instance : Lattice (C.Zone A) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left _ _ := fun _ _ h => (mem_inf.mp h).1
  inf_le_right _ _ := fun _ _ h => (mem_inf.mp h).2
  le_inf _ _ _ h g := fun _ _ hx => mem_inf.mpr ⟨h hx,g hx⟩
  le_sup_left _ V := fun _ _ hx => mem_sup.mpr ⟨_,hx,0,V.zero_mem,add_zero _⟩
  le_sup_right U _ := fun _ _ hx => mem_sup.mpr ⟨0,U.zero_mem,_,hx,zero_add _⟩
  sup_le _ _ W h g := by
    intro s x hx
    obtain ⟨_,hy,_,hz,rfl⟩ := mem_sup.mp hx
    exact W.add_mem (h hy) (g hz)

theorem legal_inf : Legal (fun A (U V : C.Zone A) => U ⊓ V) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_2) (Plot.app (Plot.app
                                                                    (Knobs.Coherent.legal_prod J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker J_2) (Plot.app (Plot.app
                                                                    (Knobs.Coherent.legal_prod J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_2) (Plot.app
                                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                    (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Knobs.legal_sub J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                                    (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
theorem legal_sup : Legal (fun A (U V : C.Zone A) => U ⊔ V) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_2) (Plot.app (Plot.app
                                                                    (Knobs.Coherent.legal_prod J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_2) (Plot.app
                                                                    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                    (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Knobs.legal_add J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2)))))

theorem le_iff : U ≤ V ↔ ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → x ∈ₕ V := by
  refine ⟨fun h _ hx => h hx, fun h => inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left,fun hx => ⟨hx,h hx⟩⟩

instance : ObsOrder (C.Zone A) G where
  holds s U V := ∀ ⦃x : C.Pin s A⦄, x ∈ₕ U → x ∈ₕ V
  holdsTop _ _ := le_iff.symm
  spec _ _ _ h := fun _ hx => h hx
  transitive _ _ _ _ h g := fun _ hx => g (h hx)

theorem leAt_iff : U ⊆[s] V ↔ ∀ ⦃x : C.Pin s A⦄, x ∈ₕ U → x ∈ₕ V := .rfl

theorem eqAt_iff : U ≡[s] V ↔ ∀ x : C.Pin s A, x ∈ₕ U ↔ x ∈ₕ V :=
  ⟨fun h _ => ⟨fun hx => h.1 hx, fun hx => h.2 hx⟩,
    fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem eqAt_mem (h : U ≡[s] V) : x ∈ₕ U ↔ x ∈ₕ V := eqAt_iff.mp h x

def dim (U : C.Zone A) : G.R := C.length U
theorem legal_dim : Legal (@dim G kx C) := C.legal_length

/-- Restrict to preimage (`U.whereIn f V`). -/
def whereIn (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) : C.Zone A :=
  ((U.prod V).ker (f.comp (Knobs.fst ..) - Knobs.snd _ _)).image (Knobs.fst ..)

theorem legal_whereIn : Legal (@whereIn G kx C) := by unfold whereIn; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                        (Plot.app (Plot.app (Plot.app (legal_image J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
                                                        (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app
                                                        (Plot.app (Plot.app (legal_ker J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_4)
                                                        (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                        (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                        (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hsub J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.app
                                                        (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_4) (Plot.app
                                                        (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                        (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                        (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app
                                                        (Knobs.Coherent.legal_fst J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                        (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                        (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4)
  (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))

@[simp] theorem mem_whereIn {V : C.Zone B} {f : kx.Arr A B} :
    x ∈ₕ U.whereIn f V ↔ x ∈ₕ U ∧ C.act f x ∈ₕ V := by
  simp [whereIn,_root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image,Pin.exists_pair,sub_eq_zero]

end Zone
end OAI.NumberTheory.RankCircuits.HX
