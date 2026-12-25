-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Weight
public import OAI.NumberTheory.RankCircuits.HX.Join
public import OAI.NumberTheory.RankCircuits.HX.Leak

/-!
# Dimensions of hyperproducts; leaks for meet/join
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {I : NSA.Obj.{0}} [G.Small I]
variable {s : Obs G}

namespace Zone
variable {W : I → kx.Wire}

theorem pi_inf (U V : ∀ i, C.Zone (W i))
    (hW : Legal W) (hU : Legal U) (hV : Legal V) :
    pi (fun i => U i ⊓ V i) = pi U ⊓ pi V := by
  ext
  have p4l_1 : Legal W := id fun I => hW I
  have p4l_2 : Legal fun i => U i ⊓ V i := id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (legal_inf J) (Plot.app (hW J) a :) :) (Plot.app (hU J) a :) :) (Plot.app (hV J) a :) :)
  have p4l_3 : Legal U := id fun I => hU I
  have p4l_4 : Legal V := id fun I => hV I
  simp (disch := assumption) [forall_and]

theorem leak_pi (U V : ∀ i, C.Zone (W i))
    (hW : Legal W) (hU : Legal U) (hV : Legal V) :
    (pi U).leak (pi V) = Scale.sum (fun i => (U i).leak (V i)) := by
  unfold leak
  rw [← pi_inf (hW := by exact fun I => hW I) (hU := by exact fun I => hU I) (hV := by exact fun I => hV I) U V, dim_pi (hW := by exact fun I => hW I) (hU := by exact fun I => hU I) U, dim_pi (hW := by exact fun I => hW I)
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_inf J) (Plot.app (hW J) a)) (Plot.app (hU J) a)) (Plot.app (hV J) a)) (fun i => U i ⊓ V i)]
  (rw [Scale.sum_sub (I := I) (G := G)]; exacts [fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (Plot.app (hW J) a)) (Plot.app (hU J) a), fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (Plot.app
     (hW J) a)) (Plot.app (Plot.app (Plot.app (legal_inf J) (Plot.app (hW J) a)) (Plot.app (hU J) a)) (Plot.app (hV J) a))])

end Zone

namespace Obj
variable {A : I → C.Obj}

namespace Sub

theorem leak_pi (U V : ∀ i, (A i).Sub)
    (hA : Legal A) (hU : Legal U) (hV : Legal V) :
    (pi U).leak (pi V) = Scale.sum (fun i => (U i).leak (V i)) := by
  rw [← leak_zone,zone_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I),zone_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hV I)]
  simpa only [leak_zone] using Zone.leak_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_zone J) (Plot.app (hA J) a)) (Plot.app (hU J) a))
    (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_zone J) (Plot.app (hA J) a)) (Plot.app (hV J) a)) (fun i => (U i).zone) (fun i => (V i).zone)

theorem dim_pi (U : ∀ i, (A i).Sub)
    (hA : Legal A) (hU : Legal U) :
    (pi U).dim = Scale.sum (fun i => (U i).dim) := by
  simpa using leak_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_bot J) (Plot.app (hA J) a)) U (fun _ => ⊥)

variable {X : C.Obj}

theorem leak_meet_le (U V : I → X.Sub)
    (hU : Legal U) (hV : Legal V) :
    (⋀ₕ i, U i).leak (⋀ₕ i, V i) ≤ Scale.sum (fun i => (U i).leak (V i)) := by
  rw [← leak_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hU := by exact fun I => hU I) (hV := by exact fun I => hV I) U V]
  exact Hom.leak_preimage_le ..

theorem leak_join_le (U V : I → X.Sub)
    (hU : Legal U) (hV : Legal V) :
    (⋁ₕ i, U i).leak (⋁ₕ i, V i) ≤ Scale.sum (fun i => (U i).leak (V i)) := by
  rw [join_eq (hU := by exact fun I => hU I),join_eq (hU := by exact fun I => hV I),← leak_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hU := by exact fun I => hU I) (hV := by exact fun I => hV I) U V]
  exact Hom.leak_image_le ..

theorem leak_meet (W : X.Sub) (U : I → X.Sub) (hU : Legal U) :
    W.leak (⋀ₕ i, U i) ≤ Scale.sum (fun i => W.leak (U i)) :=
  (leak_mono_left (le_meet (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto W J) (fun _ => le_refl W)) _).trans (leak_meet_le (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto W J) (hV := by exact fun I => hU I)
    (fun _ => W) U)

theorem join_leak (U : I → X.Sub) (W : X.Sub) (hU : Legal U) :
    (⋁ₕ i, U i).leak W ≤ Scale.sum (fun i => (U i).leak W) :=
  (leak_anti_right _ (join_le (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto W J) (fun _ => le_refl W))).trans (leak_join_le (hU := by exact fun I => hU I) (hV := by exact fun I_1 => plot_fun fun J r x a => legal_auto W J) U
    (fun _ => W))

theorem dim_join_le (U : I → X.Sub) (hU : Legal U) :
    (⋁ₕ i, U i).dim ≤ Scale.sum (fun i => (U i).dim) := by
  simpa using join_leak (hU := by exact fun I => hU I) U ⊥

end Sub

theorem dim_pi (A : I → C.Obj) (hA : Legal A) :
    (Πₕ i, A i).dim = Scale.sum (fun i => (A i).dim) := by
  unfold dim
  rw [← Sub.pi_top (hA := by exact fun I => hA I),Sub.dim_pi (hA := by exact fun I => hA I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hA J) a)) (fun i => (⊤ : (A i).Sub))]

end Obj

end OAI.NumberTheory.RankCircuits.HX
