-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.HX.RollPi
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj
namespace Sub

theorem roll_prod (U : X.Sub) (V : Y.Sub) (t : G.R) :
    (U.prod V).roll t = (U.roll t).prod (V.roll t) := by
  apply ext; rw [El.forall_pair]
  simp [mem_roll,El.exists_pair,El.pair_roll]
  intro x y
  exact ⟨by rintro ⟨_,_,⟨a,b⟩,c,d⟩; exact ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩,
    by rintro ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩; exact ⟨_,_,⟨a,b⟩,c,d⟩⟩

theorem Free.prod (u : U.Free B m) {V : Y.Sub} (v : V.Free B n) :
    (U.prod V).Free B (m+n) where
  nonneg := u.nonneg
  dim_roll t := by
    rw [roll_prod,dim_prod,u.dim_roll,v.dim_roll,mul_add]

end Sub

theorem rollIm_prod (X Y : C.Obj) (t : G.R) :
    (X ×ₕ Y).rollIm t = (X.rollIm t).prod (Y.rollIm t) :=
  Sub.roll_prod ⊤ ⊤ t

theorem Free.prod (x : X.Free B m) (y : Y.Free B n) :
    (X ×ₕ Y).Free B (m+n) := Sub.Free.prod x y

variable {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
  {W : ∀ i, (A i).Sub} {r : I → G.R}

theorem Sub.free_pi (b : 0 ≤ B) (h : ∀ i, (W i).Free B (r i))
    (ha : Legal A) (hw : Legal W) (hr : Legal r) :
    (Sub.pi W).Free B (Scale.sum r) where
  nonneg := b
  dim_roll t := by
    rw [Sub.roll_pi (hF := by exact fun I => ha I) (hV := by exact fun I => hw I), Sub.dim_pi (hA := by exact fun I => ha I)
      (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_roll J) (Plot.app (ha J) ‹Plot x›)) (Plot.app (hw J) ‹Plot x›)) (legal_auto t J)) (fun i => (W i).roll t), ← Scale.sum_mul _ hr]
    congr 1
    exact funext fun i => (h i).dim_roll t

theorem free_pi (b : 0 ≤ B) (h : ∀ i, (A i).Free B (r i))
    (ha : Legal A) (hr : Legal r) :
    (Πₕ i, A i).Free B (Scale.sum r) := by
  rw [Free, ← Sub.pi_top (hA := by exact fun I => ha I)]
  exact Sub.free_pi (ha := by exact fun I => ha I) (hw := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (ha J) ‹Plot x›)) (hr := by exact fun I => hr I) b h

end Obj
end OAI.NumberTheory.RankCircuits.HX
