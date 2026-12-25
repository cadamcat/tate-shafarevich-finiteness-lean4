-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Point
public import OAI.NumberTheory.EllipticRank.Engine.Pack
public import OAI.NumberTheory.RankCircuits.NSA.Select

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor.Point
open Knobs

variable {J : NSA.Obj.{0}} [o.q.Small J] {W : J → K.Wire}

theorem tuple_ext (h : Legal W) (p q : H.Point o (pi W))
    (e : ∀ j, H.act (eval W j) p = H.act (eval W j) q) :
    p = q := by
  have := o.small J
  obtain ⟨x,hx,rfl⟩ := p.rep
  obtain ⟨y,hy,rfl⟩ := q.rep
  rw [hx.snap_eq hy]
  let z j := H.send (eval W j) (x-y)
  have l : Legal z := by unfold z; exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_send H J_1) (legal_auto (pi W) J_1)) (Plot.app (h J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app
                           (Coherent.legal_eval J_1) (legal_auto J J_1)) (plot_proof fun i => K.arity)) (h J_1)) ‹Plot x_1›)) (legal_auto (x - y) J_1)
  rw [show x-y = H.pack z from (H.pack_ext h _ _ (H.pack_eval h l)).symm]
  refine H.pack_silent h l (fun j => (hx.sub hy).send _) (fun j => ?_)
  unfold z
  rw [send_sub,← (hx.send _).snap_eq (hy.send _),← hx.act,← hy.act,e]

open Classical in
def tuple {J : NSA.Obj.{0}} [o.q.Small J] {W : J → K.Wire}
    (a : ∀ j, H.Point o (W j)) : H.Point o (pi W) :=
  if h : ∃ p, ∀ j, H.act (eval W j) p = a j then h.choose else 0

theorem tuple_eval (h : Legal W) {a : ∀ j, H.Point o (W j)} (ha : Legal a) (j : J) :
    H.act (eval W j) (tuple a) = a j := by
  have := o.small J
  have ex : ∃ p, ∀ j, H.act (eval W j) p = a j := by
    obtain ⟨x,l,hx,rfl⟩ := rep_point ha
    exact ⟨H.snap o (H.pack x),fun i => by rw [(H.pack_live h l hx).act,H.pack_eval h l]⟩
  rw [tuple,dif_pos ex]; exact ex.choose_spec j

theorem legal_tuple : Legal (@Motor.Point.tuple _ _ _ _ H o) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), Scale.Small o.q (x i)), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (x i) → K.Wire), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → (j : Obj.El
    (x i)) → Point H o (x_2 i j)), Plot x_3 → Plot fun i => tuple (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1
    (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j))
    (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I J hJ sm hsm W hW a ha => (?_ : Plot fun i => tuple (a i))
  have : ∀ i, G.Small (J i) := fun _ => o.small _
  obtain ⟨z,hz,h⟩ := select2 hJ.asLegal (fun i j w => Depicts w (a i j)) (by
    intro _ _ i hi j hj
    exact (legal_family_present_iff (fun _ => Depicts) (fun k => a (i k) (j k))).mp (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (Plot.app (Plot.asLegal ha J_1) (Plot.app (hi J_1) ‹Plot x›)) (Plot.app (hj J_1) ‹Plot x›)))
  have l (i) : Legal (z i) := by exact fun I_1 => Plot.app (hz I_1) (legal_auto i I_1)
  have g i := H.pack_live (hW.legal i) (l i) (fun j => (h i j).1)
  have eq i : tuple (a i) = H.snap o (H.pack (z i)) := by
    refine tuple_ext (hW.legal i) _ _ (fun j => ?_)
    rw [tuple_eval (hW.legal i) (ha.legal i),(g i).act,H.pack_eval (hW.legal i) (l i),(h i j).2]
  simp only [eq,plot_iff_legal]
  exact legal_snap (lx := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_pack H J_1) (Plot.app (Plot.asLegal hJ J_1) ‹Plot x›)) (plot_proof fun i => this (x i))) (Plot.app
                               (Plot.asLegal hW J_1) ‹Plot x›)) (Plot.app (hz J_1) ‹Plot x›)) g
