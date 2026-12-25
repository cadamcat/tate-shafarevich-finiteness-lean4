-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.External

/-!
# Binary product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

abbrev Obj.prod (X Y : C.Obj) : C.Obj where
  wire := Knobs.prod X.wire Y.wire
  num := X.num.prod Y.num
  den := X.den.prod Y.den
  le := by intro s z h; rw [Zone.mem_prod] at h ⊢; exact ⟨X.le h.1,Y.le h.2⟩

scoped infixr:35 " ×ₕ " => Obj.prod

theorem Obj.legal_prod : Legal (@prod G kx C) := by unfold prod; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                      (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_1) (Plot.app
                                                      (legal_wire J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app
                                                      (Plot.app (Zone.legal_prod J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
                                                      (legal_wire J_1) ‹Plot x_1›)) (Plot.app (legal_num J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
                                                      (legal_num J_1) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J_1) (Plot.app (legal_wire J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                      (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_wire J_1) ‹Plot x_1›)) (Plot.app (legal_den J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                      (plot_id J_1))))) (Plot.app (legal_den J_1) ‹Plot x_1›))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} (X Y : HX.Obj C) ⦃s : Obs G⦄ ⦃z : C.Pin s
  (Knobs.prod X.wire Y.wire)⦄ (h : Zone.contains (Zone.prod X.den Y.den) z) => Eq.mpr (id (congrArg (fun (_a : Prop) => _a) (propext Zone.mem_prod))) ⟨X.le (Eq.mp (congrArg (fun (_a : Prop) => _a) (propext Zone.mem_prod)) h).left, Y.le
  (Eq.mp (congrArg (fun (_a : Prop) => _a) (propext Zone.mem_prod)) h).right⟩) (x (ieval r i)) (x_1 i))

namespace Descends

theorem fst (X Y : C.Obj) : Descends (X ×ₕ Y) X (Knobs.fst ..) := by
  constructor <;> simp [Obj.prod]

theorem snd (X Y : C.Obj) : Descends (X ×ₕ Y) Y (Knobs.snd ..) := by
  constructor <;> simp [Obj.prod]

theorem pair {f : kx.Arr X.wire Y.wire} {g : kx.Arr X.wire Z.wire}
    (hf : Descends X Y f) (hg : Descends X Z g) :
    Descends X (Y ×ₕ Z) (f.pair g) := by
  apply mk' <;> simp [Obj.prod]
  · exact fun _ hx => ⟨hf.num hx,hg.num hx⟩
  · exact fun _ hx => ⟨hf.den hx,hg.den hx⟩

theorem inl (X Y : C.Obj) : Descends X (X ×ₕ Y) (Knobs.inl ..) := by
  apply mk' <;> simp [Obj.prod]

theorem inr (X Y : C.Obj) : Descends Y (X ×ₕ Y) (Knobs.inr ..) := by
  apply mk' <;> simp [Obj.prod]

end Descends

namespace Obj
namespace El

def fst (z : (X ×ₕ Y).El s) : X.El s := (Descends.fst X Y).act z
def snd (z : (X ×ₕ Y).El s) : Y.El s := (Descends.snd X Y).act z
def pair (x : X.El s) (y : Y.El s) : (X ×ₕ Y).El s :=
  (Descends.inl X Y).act x + (Descends.inr X Y).act y

theorem legal_fst : Legal (@fst G kx C s) := by unfold fst; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_2) (Plot.app
                                                  (Plot.app (legal_prod J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                  (plot_id J_2)))))) (plot_proof fun i => Descends.fst (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) ‹Plot x_2›
theorem legal_snd : Legal (@snd G kx C s) := by unfold snd; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_2) (Plot.app
                                                  (Plot.app (legal_prod J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app
                                                  (Plot.app (Knobs.Coherent.legal_snd J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                  (plot_id J_2)))))) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i => Descends.snd (x (ieval r
                                                  (ieval r_1 i))) (x_1 (ieval r_1 i)))) ‹Plot x_2›
theorem legal_pair : Legal (@pair G kx C s) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_add J_3)
                                                    (Plot.app (Plot.app (legal_prod J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                    (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (Plot.app (Descends.legal_act J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                    (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_prod J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                    (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                    (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Knobs.Coherent.legal_inl J_3) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                    (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3)
                                                    (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i => Descends.inl (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1
                                                    (ieval r_2 i))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_act J_3)
  (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (legal_prod J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Plot.app (Knobs.Coherent.legal_inr J_3) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i =>
  Descends.inr (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))))) ‹Plot x_3›)

@[simp] theorem view_fst (p : C.Pin s (X ×ₕ Y).wire) (h : p ∈ₕ (X ×ₕ Y).num) :
    ((X ×ₕ Y).view p h).fst = X.view p.fst (Zone.mem_prod.mp h).1 := rfl

@[simp] theorem view_snd (p : C.Pin s (X ×ₕ Y).wire) (h : p ∈ₕ (X ×ₕ Y).num) :
    ((X ×ₕ Y).view p h).snd = Y.view p.snd (Zone.mem_prod.mp h).2 := rfl

@[simp] theorem pair_view (p : C.Pin s X.wire) (q : C.Pin s Y.wire)
    (h : p ∈ₕ X.num) (k : q ∈ₕ Y.num) :
    (X.view p h).pair (Y.view q k) =
      (X ×ₕ Y).view (p.pair q) (by simp [prod,h,k]) := rfl

variable (x : X.El s) (y : Y.El s) (z z' : (X ×ₕ Y).El s)

@[simp] theorem fst_pair : (x.pair y).fst = x := by
  induction x using El.ind; induction y using El.ind; simp

@[simp] theorem snd_pair : (x.pair y).snd = y := by
  induction x using El.ind; induction y using El.ind; simp

@[simp] theorem eta : z.fst.pair z.snd = z := by
  induction z using El.ind; simp

@[ext] theorem ext {z z' : (X ×ₕ Y).El s} (h : z.fst = z'.fst) (g : z.snd = z'.snd) :
    z = z' := by rw [← z.eta,h,g,eta]

@[simp] theorem pair_inj {x x' : X.El s} {y y' : Y.El s} :
    x.pair y = x'.pair y' ↔ x = x' ∧ y = y' := by
  rw [El.ext_iff]; simp

@[simp] theorem fst_zero : (0 : (X ×ₕ Y).El s).fst = 0 := by
  rw [← view_zero, view_fst, view_eq_zero]; simp

@[simp] theorem fst_add : (z+z').fst = z.fst + z'.fst := by
  induction z using El.ind; induction z' using El.ind; simp

@[simp] theorem fst_neg : (-z).fst = -z.fst := by induction z using El.ind; simp
@[simp] theorem fst_sub : (z-z').fst = z.fst - z'.fst := by simp [sub_eq_add_neg]

@[simp] theorem snd_zero : (0 : (X ×ₕ Y).El s).snd = 0 := by
  rw [← view_zero, view_snd, view_eq_zero]; simp

@[simp] theorem snd_add : (z+z').snd = z.snd + z'.snd := by
  induction z using El.ind; induction z' using El.ind; simp

@[simp] theorem snd_neg : (-z).snd = -z.snd := by induction z using El.ind; simp
@[simp] theorem snd_sub : (z-z').snd = z.snd - z'.snd := by simp [sub_eq_add_neg]

@[simp] theorem pair_zero : (0 : X.El s).pair (0 : Y.El s) = 0 := by ext <;> simp

@[simp] theorem pair_eq_zero : x.pair y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [El.ext_iff]; simp

theorem exists_pair {p : (X ×ₕ Y).El s → Prop} :
    (∃ z, p z) ↔ ∃ x y, p (pair x y) :=
  ⟨fun ⟨z,h⟩ => ⟨z.fst,z.snd,by simpa⟩, fun ⟨_,_,h⟩ => ⟨_,h⟩⟩

theorem forall_pair {p : (X ×ₕ Y).El s → Prop} :
    (∀ z, p z) ↔ ∀ x y, p (pair x y) :=
  ⟨fun h _ _ => h _,fun h z => by simpa using h z.fst z.snd⟩

end El

namespace Sub

def prod (U : X.Sub) (V : Y.Sub) : (X ×ₕ Y).Sub where
  zone := U.zone.prod V.zone
  lo := by intro s z h; rw [Zone.mem_prod] at h ⊢; exact ⟨U.lo h.1,V.lo h.2⟩
  hi := by intro s z h; rw [Zone.mem_prod] at h ⊢; exact ⟨U.hi h.1,V.hi h.2⟩

theorem legal_prod : Legal (@prod G kx C) := by unfold prod; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                                  (legal_mk J_3) (Plot.app (Plot.app (Obj.legal_prod J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_prod J_3) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (legal_wire J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_zone J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                  (Plot.app (legal_zone J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))) (plot_proof
                                                  fun i => (fun {G} {kx} {C} {X Y} U V ⦃s⦄ ⦃z⦄ h => Eq.mpr (id (congrArg (fun _a => _a) (propext Zone.mem_prod))) ⟨@lo G kx C X U s (Pin.fst z) (Eq.mp (congrArg (fun _a => _a)
                                                  (propext Zone.mem_prod)) h).left, @lo G kx C Y V s (Pin.snd z) (Eq.mp (congrArg (fun _a => _a) (propext Zone.mem_prod)) h).right⟩) (x_2 (ieval r_2 i)) (x_3 i))) (plot_proof fun i =>
  (fun {G} {kx} {C} {X Y} U V ⦃s⦄ ⦃z⦄ h => Eq.mpr (id (congrArg (fun _a => _a) (propext Zone.mem_prod))) ⟨@hi G kx C X U s (Pin.fst z) (Eq.mp (congrArg (fun _a => _a) (propext Zone.mem_prod)) h).left, @hi G kx C Y V s (Pin.snd z) (Eq.mp
  (congrArg (fun _a => _a) (propext Zone.mem_prod)) h).right⟩) (x_2 (ieval r_2 i)) (x_3 i))

@[simp] theorem mem_prod {z : (X ×ₕ Y).El s} {U : X.Sub} {V : Y.Sub} :
    z ∈ₕ U.prod V ↔ z.fst ∈ₕ U ∧ z.snd ∈ₕ V := by
  induction z using El.ind; simp [prod]

@[simp] theorem dim_prod (U : X.Sub) (V : Y.Sub) :
    (U.prod V).dim = U.dim + V.dim := by
  simp [dim,prod]
  abel

end Sub

@[simp] theorem dim_prod : (X ×ₕ Y).dim = X.dim + Y.dim :=
  Sub.dim_prod (⊤ : X.Sub) (⊤ : Y.Sub)

end Obj

namespace Descends
open Obj

@[simp] theorem fst_act (z : (X ×ₕ Y).El s) : (fst X Y).act z = z.fst := rfl
@[simp] theorem snd_act (z : (X ×ₕ Y).El s) : (snd X Y).act z = z.snd := rfl

theorem comp_act {f : kx.Arr X.wire Y.wire} {g : kx.Arr Y.wire Z.wire}
    (hg : Descends Y Z g) (hf : Descends X Y f) (x : X.El s) :
    (hg.comp hf).act x = hg.act (hf.act x) := by
  induction x using El.ind
  simp

theorem pair_act {f : kx.Arr X.wire Y.wire} {g : kx.Arr X.wire Z.wire}
    (hf : Descends X Y f) (hg : Descends X Z g) (x : X.El s) :
    (hf.pair hg).act x = (hf.act x).pair (hg.act x) := by
  induction x using El.ind
  simp

@[simp] theorem id_act (x : X.El s) : (id X).act x = x := by
  induction x using El.ind
  simp

@[simp] theorem inl_act (x : X.El s) : (inl X Y).act x = x.pair 0 := by
  induction x using El.ind
  rw [← Y.view_zero, El.pair_view]
  simp

@[simp] theorem inr_act (y : Y.El s) : (inr X Y).act y = El.pair 0 y := by
  induction y using El.ind
  rw [← X.view_zero, El.pair_view]
  simp

end Descends
end OAI.NumberTheory.RankCircuits.HX
