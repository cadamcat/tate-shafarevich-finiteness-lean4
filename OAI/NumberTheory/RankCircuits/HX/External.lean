-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Sub

/-!
# External maps

When an internal wire map respects numerator and denominator it
yields a map on elements, with image and preimage operations satisfying
rank-nullity. Later this forms a morphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

/-- The wire map restricts and descends. -/
structure Descends (X Y : C.Obj) (f : kx.Arr X.wire Y.wire) : Prop where
  num_image : X.num.image f ≤ Y.num
  den_image : X.den.image f ≤ Y.den

namespace Descends

variable {f : kx.Arr X.wire Y.wire} {p : C.Pin s X.wire}

theorem num (h : Descends X Y f) (hp : p ∈ₕ X.num) : C.act f p ∈ₕ Y.num :=
  h.num_image (Zone.act_mem_image _ hp)

theorem den (h : Descends X Y f) (hp : p ∈ₕ X.den) : C.act f p ∈ₕ Y.den :=
  h.den_image (Zone.act_mem_image _ hp)

theorem mk' (hn : ∀ ⦃p : C.Pin ⊤ X.wire⦄, p ∈ₕ X.num → C.act f p ∈ₕ Y.num)
    (hd : ∀ ⦃p : C.Pin ⊤ X.wire⦄, p ∈ₕ X.den → C.act f p ∈ₕ Y.den) :
    Descends X Y f :=
  ⟨Zone.image_le_iff.mpr hn, Zone.image_le_iff.mpr hd⟩

theorem id (X : C.Obj) : Descends X X (Knobs.id _) := by apply mk' <;> simp

theorem zero (X Y : C.Obj) : Descends X Y 0 := by apply mk' <;> simp

theorem comp {g : kx.Arr Y.wire Z.wire} (hg : Descends Y Z g) (hf : Descends X Y f) :
    Descends X Z (g.comp f) :=
  mk' (fun _ hp => by rw [act_comp]; exact hg.num (hf.num hp))
    (fun _ hp => by rw [act_comp]; exact hg.den (hf.den hp))

theorem add {g : kx.Arr X.wire Y.wire} (hf : Descends X Y f) (hg : Descends X Y g) :
    Descends X Y (f+g) := by
  apply mk' <;> intro p hp <;> rw [act_add_map]
  · exact Y.num.add_mem (hf.num hp) (hg.num hp)
  · exact Y.den.add_mem (hf.den hp) (hg.den hp)

theorem neg (h : Descends X Y f) : Descends X Y (-f) := by
  apply mk' <;> intro p hp <;> simp
  · exact h.num hp
  · exact h.den hp

theorem sub {g : kx.Arr X.wire Y.wire} (hf : Descends X Y f) (hg : Descends X Y g) :
    Descends X Y (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg

end Descends

namespace Obj

/-- Define by representatives. -/
def lift {α : Sort*} (g : ∀ p : C.Pin s X.wire, p ∈ₕ X.num → α)
    (h : ∀ p q hp hq, p-q ∈ₕ X.den → g p hp = g q hq) :
    X.El s → α :=
  Quotient.lift (fun p => g p.1 p.2) (by
    intro p q e
    have hv : X.view p.1 p.2 = X.view q.1 q.2 := Quotient.sound e
    exact h _ _ _ _ (view_eq.mp hv))

end Obj

namespace Descends
variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

def act : X.El s → Y.El s :=
  Obj.lift (fun _ hp => Y.view _ (h.num hp)) fun p q _ _ e => by
    rw [view_eq, ← act_sub]
    exact h.den e

@[simp] theorem act_view (p : C.Pin s X.wire) (hp : p ∈ₕ X.num) :
    h.act (X.view p hp) = Y.view (C.act f p) (h.num hp) := rfl

theorem legal_act : Legal (@act G kx C s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → kx.Arr (x i).wire (x_1 i).wire), Plot x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Descends (x i)
    (x_1 i) (x_2 i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Obj.El (x i) s), Plot x_4 → Plot fun i => act (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun
    fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun I X hX Y hY f hf h hh x hx => (?_ : Plot fun i => act (h i) (x i))
  obtain ⟨p,hp,k,rfl⟩ := plot_el hx
  simp only [act_view]
  exact Plot.app
          (Plot.app (Plot.app (legal_view I) hY)
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (C.legal_act s I) (Plot.app (legal_wire I) hX))
                  (Plot.app (legal_wire I) hY))
                hf)
              hp))
          (plot_proof fun i => num (h i) (k i))

/-- (Low-level) image and preimage operations. -/
def push (U : X.Sub) : Y.Sub :=
  ⟨U.zone.image f ⊔ Y.den, le_sup_right, sup_le
    ((Zone.image_mono f U.hi).trans h.num_image) Y.le⟩

def pull (V : Y.Sub) : X.Sub :=
  ⟨X.num.whereIn f V.zone,
    by
      intro s x hx; rw [Zone.mem_whereIn]
      exact ⟨X.le hx,V.lo (h.den hx)⟩,
    by intro s x hx; exact (Zone.mem_whereIn.mp hx).1⟩

theorem legal_push : Legal (@push G kx C) := by unfold push; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app
                                                     (Zone.legal_image J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Sub.legal_zone J_4) (Plot.app
                                                     (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) :) a_4 :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :)
                                                     (Plot.app (legal_den J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) :) :) (plot_proof fun i => push._proof_1 (x_4 i)) :) (plot_proof fun i => push._proof_2 (x_3 (ieval r_3 i)) (x_4 i)) :)
theorem legal_pull : Legal (@pull G kx C) := by unfold pull; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                  (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → kx.Arr (x (ieval r
                                                  (ieval r_1 j))).wire (x_1 (ieval r_1 j)).wire) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Descends (x (ieval r
                                                  (ieval r_1 (ieval r_2 j)))) (x_1 (ieval r_1 (ieval r_2 j))) (x_2 (ieval r_2 j))) (a_3 : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (Arr ↑J_4 ↑J_3))
                                                  (x_4 : (j : NSA.Obj.El ↑J_4) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (a_4 : Plot x_4) => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_4) (Plot.app
                                                  (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_whereIn J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4)
                                                  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (legal_num J_4) (Plot.app (Plot.asLegal a J_4)
                                                  (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app
                                                  (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Sub.legal_zone J_4) (Plot.app (Plot.asLegal a_1 J_4)
                                                  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
                                                  (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} {f : kx.Arr X.wire Y.wire} (h : Descends X Y f) (V : Obj.Sub Y) ⦃s : Obs G⦄ ⦃x : C.Pin s X.wire⦄ (hx : Zone.contains X.den x) =>
                                                  Eq.mpr (_root_.id (congrArg (fun (_a : Prop) => _a) (propext Zone.mem_whereIn))) ⟨X.le hx, V.lo (den h hx)⟩) (x_3 (ieval r_3 i)) (x_4 i))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
  (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} {f : kx.Arr X.wire Y.wire} (V : Obj.Sub Y) ⦃s : Obs G⦄ ⦃x : C.Pin s X.wire⦄ (hx : Zone.contains (Zone.whereIn X.num f V.zone) x) => (Zone.mem_whereIn.mp hx).left) (x_4 i))

theorem mem_push {U : X.Sub} {y : Y.El s} :
    y ∈ₕ h.push U ↔ ∃ x, x ∈ₕ U ∧ h.act x = y := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    change p ∈ₕ U.zone.image f ⊔ Y.den at hp
    obtain ⟨_,ha,q,hq,rfl⟩ := Zone.mem_sup.mp hp
    obtain ⟨p,k,rfl⟩ := Zone.mem_image.mp ha
    exact ⟨X.view p (U.hi k), Sub.view_mem.mpr k, by simpa⟩
  · rintro ⟨_,⟨p,k,rfl⟩,rfl⟩
    rw [act_view, Sub.view_mem]
    exact (show U.zone.image f ≤ (h.push U).zone from le_sup_left) (Zone.act_mem_image f k)

@[simp] theorem mem_pull {V : Y.Sub} {x : X.El s} :
    x ∈ₕ h.pull V ↔ h.act x ∈ₕ V := by
  induction x using El.ind with
  | view p k =>
    rw [Sub.view_mem,act_view,Sub.view_mem]
    simp [pull,k]

theorem dim (U : X.Sub) :
    (U ⊓ h.pull ⊥).dim + (h.push U).dim = U.dim := by
  have e : (U ⊓ h.pull ⊥).zone = U.zone.whereIn f Y.den := by
    ext
    simp [pull]
    exact fun hx _ => U.hi hx
  unfold Sub.dim
  rw [e, Zone.dim_whereIn, Zone.leak_eq]
  change _ + ((U.zone.image f ⊔ Y.den).dim - _) = _
  abel

end Descends
end OAI.NumberTheory.RankCircuits.HX
