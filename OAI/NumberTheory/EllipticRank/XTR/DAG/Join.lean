-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.EllipticRank.XTR.Iter

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Sector

def pair (l r : V.Sub) : V.Sector :=
  ⟨l ⊓ r, r, inf_le_right⟩

theorem legal_pair : Legal (@pair G κ C) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app
                                                 (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_2) (Plot.app
                                                 (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) ‹Plot x_2›) (plot_proof fun i => (fun {G} {κ} {C} {V} l r => inf_le_right) (x_1 (ieval r_1 i)) (x_2 i))

@[simp] theorem pair_eta (x : V.Sector) : pair x.lo x.hi = x :=
  Sector.ext (inf_eq_left.mpr x.le) rfl

variable {I : NSA.Obj.{0}} [G.Small I]

def join (x : I → V.Sector) : V.Sector :=
  pair (⋁ₕ i, (x i).lo) (⋁ₕ i, (x i).hi)

theorem legal_join : Legal (@join G κ C) := by unfold join; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_pair J_3)
                                                 (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app
                                                 (Plot.app (Plot.app (Sub.legal_join J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_proof
                                                 fun i => x_2 (ieval r_2 i))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                 (plot_id J_3)))))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (legal_lo J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                 (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app
                                                 (legal_ieval_const r_3 J_4) (plot_id J_4))) ‹Plot x_4›)))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_proof fun i => x_2 (ieval r_2 i))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (legal_hi J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))) ‹Plot x_4›)))

theorem le_join (x : I → V.Sector) (i : I) : x i ≤ join x :=
  ⟨le_inf (Sub.le_join (fun j => (x j).lo) i)
    ((x i).le.trans (Sub.le_join (fun j => (x j).hi) i)),
    Sub.le_join (fun j => (x j).hi) i⟩

variable {x : I → V.Sector} {w : V.Sector}

theorem join_le (h : ∀ i, x i ≤ w) (lx : Legal x) :
    join x ≤ w :=
  ⟨inf_le_left.trans (Sub.join_le (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_lo J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (fun i => (h i).1)), Sub.join_le
    (hU := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_hi J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (fun i => (h i).2)⟩

theorem join_le_iff (lx : Legal x) :
    join x ≤ w ↔ ∀ i, x i ≤ w :=
  ⟨fun h i => (le_join _ _).trans h, fun h => join_le (lx := by exact fun I => lx I) h⟩

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
