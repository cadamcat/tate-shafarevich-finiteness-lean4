-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.FilmPi
public import OAI.NumberTheory.EllipticRank.Low.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

/-- Films are measured at an aggregate unit. -/
class Sized (h : Hall r) (t : Tune r.G r.L) : Prop where
  fits (a : r.sig.Wire) : t.Fits (h.box a).dim

namespace Film

def len (U : Film h a) (t : Tune r.G r.L) : r.L.R :=
  t.score U.montage.dim

def Same (t : Tune r.G r.L) (U V : Film h a) : Prop :=
  U.montage ≡[t.zoom ⊤] V.montage

variable {U V W : Film h a}

@[refl, simp] theorem Same.refl : U.Same t U := EqAt.refl _
@[symm] theorem Same.symm (e : U.Same t V) : V.Same t U := EqAt.symm e
theorem Same.trans (e : U.Same t V) (f : V.Same t W) : U.Same t W := EqAt.trans e f

variable [Sized h t]

theorem fits_dim (U : Film h a) : t.Fits U.montage.dim :=
  (Sized.fits (h := h) (t := t) a).of_le U.montage.dim_nonneg (Sub.dim_mono le_top)

theorem span_dim (U : Film h a) : t.Span U.montage.dim (U.len t) := U.fits_dim.span

theorem legal_len : Legal (fun a (U : Film h a) => U.len t) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Film h (x i)), Plot x_1 → Plot fun i => len (x_1 i) t from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a =>
    p4h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex ‹Plot x› r_2) x_1 ‹Plot x_1›
  refine fun P a ha U hU => (?_ : Plot fun i => len (U i) t)
  apply plot_iff_legal.mpr
  exact Tune.legal_score (by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (Hall.legal_box h J) (Plot.app (Plot.asLegal ha J) ‹Plot x›))) (Plot.app (Plot.app (legal_montage J) (Plot.app
    (Plot.asLegal ha J) ‹Plot x›)) (Plot.app (Plot.asLegal hU J) ‹Plot x›))) (fun i => (U i).fits_dim)

theorem span_leak (U V : Film h a) :
    t.Span (U.montage.leak V.montage) (U.len t - (U ⊓ V).len t) := by
  unfold Sub.leak
  rw [← montage_inf]
  exact U.span_dim.sub (U ⊓ V).span_dim

theorem incl_iff (U V : Film h a) (s : Obs r.L) :
    U.montage ⊆[t.zoom s] V.montage ↔ s.Vanish (U.len t - (U ⊓ V).len t) :=
  Sub.leAt_iff_vanish.trans ((U.span_leak V).vanish s)

theorem incl_top :
    U.montage ⊆[t.zoom ⊤] V.montage ↔ U.len t = (U ⊓ V).len t := by
  rw [incl_iff, vanish_top, sub_eq_zero]

theorem len_mono (e : U.montage ⊆[t.zoom ⊤] V.montage) : U.len t ≤ V.len t := by
  rw [incl_top.mp e]
  apply (U ⊓ V).span_dim.le V.span_dim
  rw [montage_inf]
  exact Sub.dim_mono inf_le_right

theorem Same.len (e : U.Same t V) : U.len t = V.len t :=
  le_antisymm (len_mono e.1) (len_mono e.2)

theorem detect (e : U.montage ⊆[t.zoom ⊤] V.montage) (s : Obs r.L) :
    V.montage ⊆[t.zoom s] U.montage ↔ s.Vanish (V.len t - U.len t) := by
  have q : V ⊓ U = U ⊓ V := by apply byFrame; simp [inf_comm]
  rw [incl_iff, q, ← incl_top.mp e]

theorem specialize (e : U.montage ⊆[t.zoom ⊤] V.montage) (s : Obs r.L) :
    U.montage ⊆[t.zoom s] V.montage := by
  rw [incl_iff, incl_top.mp e, sub_self]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val s.unit
   let q6 := Tropic.Step.zero q4
   have q10 := fun (q8 : Tropic.Good q4 false false q5) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val r.L 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (Iff.mp (@RTrop.lt r.L 0 s.unit) (@Obs.pos r.L s))
     (Tropic.Step.of_zero q4 q5 true q8)
   have q12 := fun (q1 : ¬Obs.Vanish s 0) => have q7 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v s.q) q5 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q10 rfl :)
   exact Classical.byContradiction q12)

theorem Same.mem (e : U.Same t V) {s : Obs r.L} (x : (h.box a).El (t.zoom s)) :
    x ∈ₕ U.montage ↔ x ∈ₕ V.montage :=
  ⟨fun hx => specialize e.1 s hx,fun hx => specialize e.2 s hx⟩

theorem rank (U : Film h a) (f : r.sig.Arr a b) :
    (U.ker f).len t + (U.image f).len t = U.len t := by
  apply ((U.ker f).span_dim.add (U.image f).span_dim).eq U.span_dim
  rw [montage_ker, montage_image, Hom.dim_inf_ker_add_image]

omit [Sized h t] in
theorem same_of_mem
    (e : ∀ x : (h.box a).El (t.zoom ⊤), x ∈ₕ U.montage ↔ x ∈ₕ V.montage) :
    U.Same t V :=
  ⟨fun x => (e x).mp,fun x => (e x).mpr⟩

theorem Same.image (e : U.Same t V) (f : r.sig.Arr a b) :
    (U.image f).Same t (V.image f) :=
  same_of_mem (by simp [Hom.mem_image,e.mem])

theorem Same.ker (e : U.Same t V) (f : r.sig.Arr a b) :
    (U.ker f).Same t (V.ker f) :=
  same_of_mem (by simp [e.mem])

theorem Same.prod (e : U.Same t V) {X Y : Film h b} (k : X.Same t Y) :
    (U.prod X).Same t (V.prod Y) :=
  same_of_mem (by simp [e.mem,k.mem])

theorem Same.pi {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}
    {U V : ∀ i, Film h (A i)} (hA : Legal A) (hU : Legal U) (hV : Legal V)
    (e : ∀ i, (U i).Same t (V i)) :
    (pi U).Same t (pi V) := by
  have : (t.zoom ⊤).q.Small I := inferInstanceAs (r.L.Small I)
  refine same_of_mem fun x => ?_
  rw [h.mem_pi hA hU,h.mem_pi hA hV]
  exact forall_congr' fun i => (e i).mem _

end Film
