-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.SpliceSig
public import OAI.NumberTheory.RankCircuits.HX.Sum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Cable

/-- An endpoint/respected zone. -/
structure Wall (r : Reel) (B : HX r.G r.K) (J : NSA.Obj.{0}) where
  get : ∀ a : r.sig.Wire, J → B.Zone (core a)
  legal_get : Legal get
  image {a b} (f : r.sig.Arr a b) (j) : (get a j).image (up f) ≤ get b j
  prod (a b j) : get (Knobs.prod a b) j = (get a j).prod (get b j)
  pi {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire} (j) (hA : Legal A) :
    get (Knobs.pi A) j = Zone.pi (fun i => get (A i) j)


structure Hall (r : Reel) where
  B : HX r.G r.K
  J : NSA.Obj.{0}
  [small : r.G.Small J]
  n : Wall r B J
  d : Wall r B J
  le (a j) : d.get a j ≤ n.get a j

attribute [instance] Hall.small

attribute [local instance] topSmall

namespace Hall
variable {r : Reel} (h : Hall r) {a b c : r.sig.Wire}

abbrev room (a : r.sig.Wire) (j : h.J) : h.B.Obj :=
  ⟨core a,h.n.get a j,h.d.get a j,h.le a j⟩

theorem legal_room : Legal h.room := by unfold room; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_core J_1) (Plot.app
                                          (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (Plot.app (h.n.legal_get J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                          (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (h.d.legal_get J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1)
                                          (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun i => h.le (x (ieval r_2 i)) (x_1 i))

open Obj

theorem desc (f : r.sig.Arr a b) (j : h.J) :
    Descends (h.room a j) (h.room b j) (up f) :=
  ⟨h.n.image f j,h.d.image f j⟩

def step (f : r.sig.Arr a b) (j : h.J) : h.room a j ⟶ₕ h.room b j :=
  (h.desc f j).hom

theorem legal_step : Legal (@step r h) := by unfold step; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => plot_fun fun J_3 r_4 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                               (Descends.legal_hom J_3) (Plot.app (Plot.app (legal_room h J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                                               (legal_ieval_const r_4 J_3) (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.app (legal_room h J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                                               (legal_ieval_const r_4 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_up J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                                               (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                                               (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (plot_proof fun i => desc h (x_2 (ieval r_4 i))
  (x_3 i))

@[simp] theorem step_view (f : r.sig.Arr a b) (j : h.J) {s : Obs r.G}
    (x : h.B.Pin s (h.room a j).wire) (hx : x ∈ₕ (h.room a j).num) :
    h.step f j ((h.room a j).view x hx) =
      (h.room b j).view (h.B.act (up f) x) ((h.desc f j).num hx) :=
  (h.desc f j).hom_view ..

@[simp] theorem step_id (j) : h.step (Knobs.id a) j = Hom.id _ := rfl
@[simp] theorem step_zero (j) : h.step (0 : r.sig.Arr a b) j = 0 := rfl

@[simp] theorem step_comp (g : r.sig.Arr b c) (f : r.sig.Arr a b) (j) :
    h.step (g.comp f) j = (h.step g j).comp (h.step f j) := by
  ext x
  induction x using El.ind
  simp [up_comp,HX.act_comp]

@[simp] theorem step_add (f g : r.sig.Arr a b) (j) :
    h.step (f + g) j = h.step f j + h.step g j := by
  ext x
  induction x using El.ind
  simp
  rw [up_add,HX.act_add_map]
  simp

abbrev box (a : r.sig.Wire) : h.B.Obj := Obj.pi (h.room a)

theorem legal_box : Legal h.box := by unfold box; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (legal_auto h.J J)) (plot_proof fun i => h.small)) (Plot.app (legal_room h J) ‹Plot x›)

def shift (f : r.sig.Arr a b) : h.box a ⟶ₕ h.box b := Hom.block (h.step f)

theorem legal_shift : Legal (@shift r h) := by unfold shift; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J_2)
                                                 (legal_auto h.J J_2)) (plot_proof fun i => h.small)) (Plot.app (legal_room h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app
                                                 (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (legal_room h J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app
  (Plot.app (legal_step h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2)
  (plot_id J_2)))) ‹Plot x_2›)

@[simp] theorem eval_shift (f : r.sig.Arr a b) {s : Obs r.G} (x : (h.box a).El s)
    (j : h.J) :
    (h.shift f x).eval j = h.step f j (x.eval j) := Hom.eval_block (by exact fun I => Plot.app (legal_room h I) (legal_auto a I)) (by exact fun I => Plot.app (legal_room h I) (legal_auto b I))
      (by exact fun I => Plot.app (Plot.app (Plot.app (legal_step h I) (legal_auto a I)) (legal_auto b I)) (legal_auto f I))

@[simp] theorem shift_id : h.shift (Knobs.id a) = Hom.id _ := by
  ext x j
  simp

@[simp] theorem shift_zero : h.shift (0 : r.sig.Arr a b) = 0 := by
  ext x j
  simp

@[simp] theorem shift_comp (g : r.sig.Arr b c) (f : r.sig.Arr a b) :
    h.shift (g.comp f) = (h.shift g).comp (h.shift f) := by
  ext x j
  simp

@[simp] theorem shift_add (f g : r.sig.Arr a b) :
    h.shift (f + g) = h.shift f + h.shift g := by
  ext x j
  simp
  rw [step_add]
  simp

/-- Packed action. Useful in cost calculations. -/
def boost (f : r.sig.Arr a b) : r.K.Arr (h.box a).wire (h.box b).wire :=
  Knobs.block (fun _ : h.J => up f)

theorem legal_boost : Legal (@boost r h) := by unfold boost; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => plot_fun fun J_2 r_3 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.legal_block J_2)
                                                 (legal_auto h.J J_2)) (plot_proof fun i => r.K.arity)) (plot_fun fun J_3 r_4 x_3 a => Plot.app (legal_wire J_3) (Plot.app (Plot.app (legal_room h J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
                                                 (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) ‹Plot x_3›))) (plot_fun fun J r_4 x a => Plot.app
                                                 (legal_wire J) (Plot.app (Plot.app (legal_room h J) (Plot.app (Plot.asLegal ‹Plot x_1› J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (plot_id J))))) ‹Plot x›)))
                                                 (plot_fun fun J_3 r_4 x_3 a => Plot.app (Plot.app (Plot.app (legal_up J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3)
  (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
  (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))

theorem packs (f : r.sig.Arr a b) : Descends (h.box a) (h.box b) (h.boost f) :=
  Descends.block (hA := by exact fun I => Plot.app (legal_room h I) (legal_auto a I)) (hB := by exact fun I => Plot.app (legal_room h I) (legal_auto b I)) (hf := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (up f) J) (h.desc f)

theorem packs_hom (f : r.sig.Arr a b) :
    (h.packs f).hom = h.shift f :=
  Descends.hom_block (hA := by exact fun I => Plot.app (legal_room h I) (legal_auto a I)) (hB := by exact fun I => Plot.app (legal_room h I) (legal_auto b I)) (hf := by exact fun I => plot_fun fun J r_1 x a_1 => legal_auto (up f) J)
    (h.desc f)

end Hall
