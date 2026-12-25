-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.SumHom

/-!
# Hyperfinite joins of subspaces
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj} {A B : I → C.Obj}


open Classical in
def Obj.Sub.join (U : I → X.Sub) : X.Sub :=
  if Legal U then (Hom.codiag I X).image (pi U) else ⊤

scoped notation3 "⋁ₕ " (...) ", " r:60:(scoped f => Obj.Sub.join f) => r

namespace Obj.Sub

theorem legal_join : Legal (@join G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj C), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i) → Obj.Sub
    (x_2 i)), Plot x_3 → Plot fun i => join (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun T I hI m hm X hX U hU => (?_ : Plot fun i => join (U i))
  simp only [join,if_pos (hU.legal _)]
  exact Plot.app
          (Plot.app
            (Plot.app
              (Plot.app (Hom.legal_image T)
                (Plot.app (Plot.app (Plot.app (Obj.legal_pi T) hI) (plot_proof fun i => m i))
                  (plot_fun fun J r x a =>
                    Plot.app (Plot.asLegal hX J) (Plot.app (legal_ieval_const r J) (plot_id J)))))
              hX)
            (Plot.app (Plot.app (Plot.app (Hom.legal_codiag T) hI) (plot_proof fun i => m i)) hX))
          (Plot.app
            (Plot.app (Plot.app (Plot.app (legal_pi T) hI) (plot_proof fun i => m i))
              (plot_fun fun J r x a =>
                Plot.app (Plot.asLegal hX J) (Plot.app (legal_ieval_const r J) (plot_id J))))
            hU)

variable {U V : I → X.Sub}

theorem join_eq (hU : Legal U) :
    (⋁ₕ i, U i) = (Hom.codiag I X).image (pi U) :=
  if_pos hU

theorem mem_join [s.q.Small I] {x : X.El s}
    (hU : Legal U) :
    x ∈ₕ (⋁ₕ i, U i) ↔
      ∃ y : I → X.El s, Legal y ∧ (∀ i, y i ∈ₕ U i) ∧ (∑ₑ i, y i) = x := by
  rw [join_eq (hU := by exact fun I => hU I),Hom.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.eval,by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J r x a => legal_auto X J))
                       (legal_auto y I_1),eval_mem hy, El.sum_eval y⟩
  · rintro ⟨y,hy,k,rfl⟩
    exact ⟨El.pi y, by (rename_i p4_1 p4_2; refine of_eq_true (?_ : contains (pi U) (El.pi y) = True); refine Eq.trans (?_ : contains (pi U) (El.pi y) = ∀ (i : NSA.Obj.El I), contains (U i) (El.eval (El.pi y) i))
                          (?_ : (∀ (a : NSA.Obj.El I), contains (U a) (El.eval (El.pi y) a)) = True); exact propext (mem_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I => hU I)); exact Eq.trans (forall_congr fun i =>
                          Eq.trans (congrArg (contains (U i)) (El.eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I => hy I))) ((fun i => eq_true (k i)) i)) (implies_true (NSA.Obj.El I))), rfl⟩


theorem le_join (U : I → X.Sub) (i : I) : U i ≤ ⋁ₕ j, U j := by
  by_cases hU : Legal U
  · rw [join_eq (hU := by exact fun I => hU I)]
    intro s x hx
    exact Hom.mem_image.mpr ⟨Hom.single (fun _ => X) i x,
      (Hom.single_mem_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hU := by exact fun I => hU I) ..).mpr hx, Hom.codiag_single i x⟩
  rw [join, if_neg hU]
  exact le_top

theorem join_leAt_iff [s.q.Small I] {W : X.Sub}
    (hU : Legal U) :
    (⋁ₕ i, U i) ⊆[s] W ↔ ∀ i, U i ⊆[s] W := by
  refine ⟨fun h i _ hx => h (le_join U i hx), ?_⟩
  intro h x hx
  obtain ⟨y,hy,k,rfl⟩ := (mem_join (hU := by exact fun I => hU I) ..).mp hx
  exact W.sum_mem (hx := by exact fun I => hy I) (fun i => h i (k i))

theorem join_le_iff {W : X.Sub}
    (hU : Legal U) :
    (⋁ₕ i, U i) ≤ W ↔ ∀ i, U i ≤ W := by
  simpa using join_leAt_iff (s := ⊤) (W := W) hU

theorem join_le {W : X.Sub} (h : ∀ i, U i ≤ W)
    (hU : Legal U) :
    (⋁ₕ i, U i) ≤ W :=
  (join_le_iff hU).mpr h

theorem join_mono (h : ∀ i, U i ≤ V i) (hU : Legal U) :
    (⋁ₕ i, U i) ≤ ⋁ₕ i, V i :=
  join_le (hU := by exact fun I => hU I) fun i => (h i).trans (le_join V i)


theorem sum_mem_join [s.q.Small I] {x : I → X.El s}
    (h : ∀ i, x i ∈ₕ U i) (hx : Legal x) :
    (∑ₑ i, x i) ∈ₕ (⋁ₕ i, U i) :=
  sum_mem (hx := by exact fun I => hx I) _ fun i => le_join U i (h i)

@[simp] theorem join_bot : (⋁ₕ _ : I, (⊥ : X.Sub)) = ⊥ := by
  rw [eq_bot_iff,join_le_iff (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto ⊥ J)]; simp

theorem join_sup (hU : Legal U) (hV : Legal V) :
    (⋁ₕ i, (U i ⊔ V i)) = (⋁ₕ i, U i) ⊔ (⋁ₕ i, V i) := by
  apply eq_of_forall_ge_iff
  rename_i p4_1
  refine of_eq_true (?_ : (∀ (a : Obj.Sub X), (join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ a ↔ ((join fun (i : NSA.Obj.El I) => U i) ⊔ join fun (i : NSA.Obj.El I) => V i) ≤ a) = True)
  refine Eq.trans (?_ : (∀ (a : Obj.Sub X), (join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ a ↔ ((join fun (i : NSA.Obj.El I) => U i) ⊔ join fun (i : NSA.Obj.El I) => V i) ≤ a) = ∀ (a : Obj.Sub X), True) (?_ : (∀ (a : Obj.Sub X), True) = True)
  refine forall_congr (?_ : ∀ (c : Obj.Sub X), ((join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ c ↔ ((join fun (i : NSA.Obj.El I) => U i) ⊔ join fun (i : NSA.Obj.El I) => V i) ≤ c) = True)
  intro c
  refine Eq.trans (?_ : ((join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ c ↔ ((join fun (i : NSA.Obj.El I) => U i) ⊔ join fun (i : NSA.Obj.El I) =>
    V i) ≤ c) = (((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c) ↔ (∀ (i : NSA.Obj.El I), U i ≤ c) ∧ ∀ (i : NSA.Obj.El I), V i ≤ c))
    (?_ : (((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c) ↔ (∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c) = True)
  refine congr (?_ : Iff ((join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ c) = Iff ((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c)) (?_ : (((join fun (i : NSA.Obj.El I) => U i) ⊔ join fun (i : NSA.Obj.El I) =>
    V i) ≤ c) = ((∀ (i : NSA.Obj.El I), U i ≤ c) ∧ ∀ (i : NSA.Obj.El I), V i ≤ c))
  refine congrArg Iff (?_ : ((join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ c) = ((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c))
  refine Eq.trans (?_ : ((join fun (i : NSA.Obj.El I) => U i ⊔ V i) ≤ c) = ∀ (i : NSA.Obj.El I), U i ⊔ V i ≤ c) (?_ : (∀ (a : NSA.Obj.El I), U a ⊔ V a ≤ c) = ((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c))
  exact propext (join_le_iff (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (legal_sup J) (legal_auto X J) :) (Plot.app (hU J) a :) :) (Plot.app (hV J) a :) :)))
  refine Eq.trans (?_ : (∀ (a : NSA.Obj.El I), U a ⊔ V a ≤ c) = ∀ (a : NSA.Obj.El I), U a ≤ c ∧ V a ≤ c) (?_ : (∀ (x : NSA.Obj.El I), U x ≤ c ∧ V x ≤ c) = ((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c))
  refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), (U i ⊔ V i ≤ c) = (U i ≤ c ∧ V i ≤ c))
  intro i
  exact propext sup_le_iff
  exact propext forall_and
  refine Eq.trans (?_ : (((join fun (i : NSA.Obj.El I) => U i) ⊔ join fun (i : NSA.Obj.El I) => V i) ≤ c) = ((join fun (i : NSA.Obj.El I) => U i) ≤ c ∧ (join fun (i : NSA.Obj.El I) => V i) ≤ c)) (?_ : ((join fun (i : NSA.Obj.El I) =>
    U i) ≤ c ∧ (join fun (i : NSA.Obj.El I) => V i) ≤ c) = ((∀ (i : NSA.Obj.El I), U i ≤ c) ∧ ∀ (i : NSA.Obj.El I), V i ≤ c))
  exact propext sup_le_iff
  refine congr (?_ : And ((join fun (i : NSA.Obj.El I) => U i) ≤ c) = And (∀ (i : NSA.Obj.El I), U i ≤ c)) (?_ : ((join fun (i : NSA.Obj.El I) => V i) ≤ c) = ∀ (i : NSA.Obj.El I), V i ≤ c)
  refine congrArg And (?_ : ((join fun (i : NSA.Obj.El I) => U i) ≤ c) = ∀ (i : NSA.Obj.El I), U i ≤ c)
  exact propext (join_le_iff (id fun I => hU I))
  exact propext (join_le_iff (id fun I => hV I))
  exact iff_self ((∀ (x : NSA.Obj.El I), U x ≤ c) ∧ ∀ (x : NSA.Obj.El I), V x ≤ c)
  exact implies_true (Obj.Sub X)

theorem pi_eq_join {U : ∀ i, (A i).Sub}
    (hA : Legal A) (hU : Legal U) :
    pi U = ⋁ₕ i, (Hom.single A i).image (U i) := by
  apply le_antisymm
  · rw [le_iff]
    intro x hx; rw [← El.sum_single_eval (hA := by exact fun I => hA I) x]
    exact sum_mem_join (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app
                                   (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i =>
      ‹Scale.Small G I›)) (hA J)) (legal_auto x J)) a)) fun i => Hom.mem_image_of_mem _ (eval_mem hx i)
  · rw [join_le_iff (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app
                                (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hU J) a))]
    intro i; rw [Hom.image_le,Hom.preimage_single_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I)]


theorem pi_sup {U V : ∀ i, (A i).Sub}
    (hA : Legal A) (hU : Legal U) (hV : Legal V) :
    pi (fun i => U i ⊔ V i) = pi U ⊔ pi V := by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (pi_eq_join (id fun I => hA I)
                    (id fun I_1 =>
                      plot_fun fun J r x a =>
                        Plot.app (Plot.app (Plot.app (legal_sup J) (Plot.app (hA J) a)) (Plot.app (hU J) a))
                          (Plot.app (hV J) a)))
                  (Eq.trans
                    (join.congr_simp (fun i => Hom.image (Hom.single A i) (U i ⊔ V i))
                      (fun i => Hom.image (Hom.single A i) (U i) ⊔ Hom.image (Hom.single A i) (V i))
                      (funext fun i => Hom.image_sup (Hom.single A i) (U i) (V i)))
                    (join_sup
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a))
                                (legal_auto (Obj.pi fun j => A j) J))
                              (Plot.app
                                (Plot.app
                                  (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J))
                                    (plot_proof fun i => ‹Scale.Small G I›))
                                  (hA J))
                                a))
                            (Plot.app (hU J) a))
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a))
                                (legal_auto (Obj.pi fun j => A j) J))
                              (Plot.app
                                (Plot.app
                                  (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J))
                                    (plot_proof fun i => ‹Scale.Small G I›))
                                  (hA J))
                                a))
                            (Plot.app (hV J) a))))))
              (congr (congrArg max (pi_eq_join (id fun I => hA I) (id fun I => hU I)))
                (pi_eq_join (id fun I => hA I) (id fun I => hV I))))
            (eq_self
              ((join fun i => Hom.image (Hom.single A i) (U i)) ⊔
                join fun i => Hom.image (Hom.single A i) (V i))))

end Obj.Sub

namespace Hom
open Obj

theorem image_join (f : X ⟶ₕ Y) {U : I → X.Sub}
    (hU : Legal U) :
    f.image (⋁ₕ i, U i) = ⋁ₕ i, f.image (U i) := by
  apply eq_of_forall_ge_iff
  rename_i p4_1
  refine of_eq_true (?_ : (∀ (a : Obj.Sub Y), image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ a ↔ (Sub.join fun (i : NSA.Obj.El I) => image f (U i)) ≤ a) = True)
  refine Eq.trans (?_ : (∀ (a : Obj.Sub Y), image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ a ↔ (Sub.join fun (i : NSA.Obj.El I) => image f (U i)) ≤ a) = ∀ (a : Obj.Sub Y), True) (?_ : (∀ (a : Obj.Sub Y), True) = True)
  refine forall_congr (?_ : ∀ (c : Obj.Sub Y), (image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ c ↔ (Sub.join fun (i : NSA.Obj.El I) => image f (U i)) ≤ c) = True)
  intro c
  refine Eq.trans (?_ : (image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ c ↔ (Sub.join fun (i : NSA.Obj.El I) => image f (U i)) ≤ c) = ((∀ (i : NSA.Obj.El I), U i ≤ preimage f c) ↔ ∀ (i : NSA.Obj.El I), U i ≤ preimage f c))
    (?_ : ((∀ (i : NSA.Obj.El I), U i ≤ preimage f c) ↔ ∀ (i : NSA.Obj.El I), U i ≤ preimage f c) = True)
  refine _root_.congr (?_ : Iff (image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ c) = Iff (∀ (i : NSA.Obj.El I), U i ≤ preimage f c)) (?_ : ((Sub.join fun (i : NSA.Obj.El I) => image f
    (U i)) ≤ c) = ∀ (a : NSA.Obj.El I), U a ≤ preimage f c)
  refine congrArg Iff (?_ : (image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ c) = ∀ (i : NSA.Obj.El I), U i ≤ preimage f c)
  refine Eq.trans (?_ : (image f (Sub.join fun (i : NSA.Obj.El I) => U i) ≤ c) = ((Sub.join fun (i : NSA.Obj.El I) => U i) ≤ preimage f c)) (?_ : ((Sub.join fun (i : NSA.Obj.El I) =>
    U i) ≤ preimage f c) = ∀ (i : NSA.Obj.El I), U i ≤ preimage f c)
  exact propext image_le
  exact propext (Sub.join_le_iff (_root_.id fun I => hU I))
  refine Eq.trans (?_ : ((Sub.join fun (i : NSA.Obj.El I) => image f (U i)) ≤ c) = ∀ (i : NSA.Obj.El I), image f (U i) ≤ c) (?_ : (∀ (a : NSA.Obj.El I), image f (U a) ≤ c) = ∀ (a : NSA.Obj.El I), U a ≤ preimage f c)
  exact propext (Sub.join_le_iff (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hU J) a :) :)))
  refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), (image f (U i) ≤ c) = (U i ≤ preimage f c))
  intro i
  exact propext image_le
  exact iff_self (∀ (i : NSA.Obj.El I), U i ≤ preimage f c)
  exact implies_true (Obj.Sub Y)

theorem image_copi_pi {U : ∀ i, (A i).Sub} {f : ∀ i, A i ⟶ₕ X}
    (hA : Legal A) (hf : Legal f) (hU : Legal U) :
    (copi f).image (Sub.pi U) = ⋁ₕ i, (f i).image (U i) := by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (congrArg (image (copi f))
                      (Sub.pi_eq_join (_root_.id fun (I : Probe) => hA I)
                        (_root_.id fun (I : Probe) => hU I)))
                    (image_join (copi f)
                      (_root_.id fun (I_1 : Probe) =>
                        plot_fun
                          fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I)
                            (a : Plot x) =>
                          (Plot.app
                              (Plot.app
                                  (Plot.app (Plot.app (legal_image J) (Plot.app (hA J) a :) :)
                                      (legal_auto (Obj.pi fun (j : NSA.Obj.El I) => A j) J) :)
                                  (Plot.app
                                      (Plot.app
                                          (Plot.app (Plot.app (legal_single J) (legal_auto I J) :)
                                              (plot_proof fun (i : NSA.Obj.El ↑J) => ‹Scale.Small G I›) :)
                                          (hA J) :)
                                      a :) :)
                              (Plot.app (hU J) a :) :))))
                  (Sub.join.congr_simp (fun (i : NSA.Obj.El I) => image (copi f) (image (single A i) (U i)))
                    (fun (i : NSA.Obj.El I) => image (f i) (U i))
                    (funext fun (i : NSA.Obj.El I) =>
                      Eq.trans
                        ((fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : HX.Obj C} (g : Hom Y Z)
                              (f : Hom X Y) (U : Obj.Sub X) =>
                            Eq.symm (image_comp g f U))
                          (copi f) (single A i) (U i))
                        (congrFun'
                          (congrArg image
                            (copi_comp_single (_root_.id fun (I : Probe) => hA I)
                              (_root_.id fun (I : Probe) => hf I)))
                          (U i))))))
              (Sub.join fun (i : NSA.Obj.El I) => image (f i) (U i)))
            (eq_self (Sub.join fun (i : NSA.Obj.El I) => image (f i) (U i))))

theorem preimage_pi_pi {U : ∀ i, (A i).Sub} {f : ∀ i, X ⟶ₕ A i}
    (hA : Legal A) (hf : Legal f) (hU : Legal U) :
    (pi f).preimage (Sub.pi U) = ⋀ₕ i, (f i).preimage (U i) := by
  ext; (rename_i p4_1 p4_2; refine of_eq_true (?_ : (Sub.contains (preimage (pi f) (Sub.pi U)) p4_2 ↔ Sub.contains (Sub.meet fun (i : NSA.Obj.El I) => preimage (f i) (U i)) p4_2) = True); refine Eq.trans (?_ : (Sub.contains (preimage (pi f)
          (Sub.pi U)) p4_2 ↔ Sub.contains (Sub.meet fun (i : NSA.Obj.El I) => preimage (f i) (U i)) p4_2) = ((∀ (i : NSA.Obj.El I), Sub.contains (U i) (apply (f i) p4_2)) ↔ ∀ (i : NSA.Obj.El I), Sub.contains (U i) (apply (f i) p4_2)))
          (?_ : ((∀ (i : NSA.Obj.El I), Sub.contains (U i) (apply (f i) p4_2)) ↔ ∀ (i : NSA.Obj.El I), Sub.contains (U i) (apply (f i) p4_2)) = True); refine _root_.congr (?_ : Iff (Sub.contains (preimage (pi f) (Sub.pi U)) p4_2) = Iff
          (∀ (i : NSA.Obj.El I), Sub.contains (U i) (apply (f i) p4_2))) (?_ : Sub.contains (Sub.meet fun (i : NSA.Obj.El I) => preimage (f i) (U i)) p4_2 = ∀ (a : NSA.Obj.El I), Sub.contains (U a) (apply (f a) p4_2)); refine congrArg Iff
          (?_ : Sub.contains (preimage (pi f) (Sub.pi U)) p4_2 = ∀ (a : NSA.Obj.El I), Sub.contains (U a) (apply (f a) p4_2)); refine Eq.trans (?_ : Sub.contains (preimage (pi f) (Sub.pi U)) p4_2 = Sub.contains (Sub.pi U) (apply
          (pi f) p4_2)) (?_ : Sub.contains (Sub.pi U) (apply (pi f) p4_2) = ∀ (a : NSA.Obj.El I), Sub.contains (U a) (apply (f a) p4_2)); exact propext mem_preimage; refine Eq.trans (?_ : Sub.contains (Sub.pi U) (apply
          (pi f) p4_2) = ∀ (i : NSA.Obj.El I), Sub.contains (U i) (El.eval (apply (pi f) p4_2) i)) (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (U a) (El.eval (apply (pi f) p4_2) a)) = ∀ (a : NSA.Obj.El I), Sub.contains (U a) (apply
          (f a) p4_2)); exact propext (Sub.mem_pi (_root_.id fun I => hA I) (_root_.id fun I => hU I)); exact forall_congr fun i => congrArg (Sub.contains (U i)) (eval_pi (_root_.id fun I => hA I) (_root_.id fun I => hf I)); refine Eq.trans
          (?_ : Sub.contains (Sub.meet fun (i : NSA.Obj.El I) => preimage (f i) (U i)) p4_2 = ∀ (i : NSA.Obj.El I), Sub.contains (preimage (f i) (U i)) p4_2) (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (preimage (f a)
          (U a)) p4_2) = ∀ (a : NSA.Obj.El I), Sub.contains (U a) (apply (f a) p4_2)); exact propext (Sub.mem_meet (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_preimage J) (legal_auto X J) :)
          (Plot.app (hA J) a :) :) (Plot.app (hf J) a :) :) (Plot.app (hU J) a :) :))); refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), Sub.contains (preimage (f i) (U i)) p4_2 = Sub.contains (U i) (apply (f i) p4_2)); intro i;
          exact propext mem_preimage; exact iff_self (∀ (i : NSA.Obj.El I), Sub.contains (U i) (apply (f i) p4_2)))


theorem ker_pi {f : ∀ i, X ⟶ₕ A i}
    (hA : Legal A) (hf : Legal f) :
    (pi f).ker = ⋀ₕ i, (f i).ker := by
  simpa using preimage_pi_pi (U := fun _ => ⊥) hA hf (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_bot J) (Plot.app (hA J) a))

theorem range_copi {f : ∀ i, A i ⟶ₕ X}
    (hA : Legal A) (hf : Legal f) :
    (copi f).range = ⋁ₕ i, (f i).range := by
  exact Eq.mp
          (congrFun' (congrArg Eq (congrArg (image (copi f)) (Sub.pi_top (_root_.id fun I => hA I))))
            (Sub.join fun i => range (f i)))
          (image_copi_pi hA hf fun I_1 =>
            plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hA J) a))

end Hom

namespace Obj.Sub

theorem lift_join {T : NSA.Obj} [Testable T]
    {J : T → NSA.Obj.{0}} [∀ t, G.Small (J t)] [∀ t, s.q.Small (J t)]
    {A : T → C.Obj} (U : ∀ t, J t → (A t).Sub) (x : ∀ t, (A t).El s)
    (h : ∀ t, x t ∈ₕ (⋁ₕ i, U t i))
    (hJ : Legal J) (hA : Legal A)
    (hU : Legal U) (hx : Legal x) :
    ∃ y : ∀ t, J t → (A t).El s, Legal y ∧
      ∀ t, (∀ i, y t i ∈ₕ U t i) ∧ (∑ₑ i, y t i) = x t := by
  obtain ⟨y,hy,k⟩ := Hom.lift_image (hX := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Obj.legal_pi J_1) (Plot.app (hJ J_1) a)) (plot_proof fun i => ‹∀ (t : NSA.Obj.El T), Scale.Small G (J t)› (x i))) (plot_fun
    fun J_2 r x_1 a_1 => Plot.app (hA J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) (hY := by exact fun I => hA I)
    (hf := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Hom.legal_codiag J_1) (Plot.app (hJ J_1) a)) (plot_proof fun i => ‹∀ (t : NSA.Obj.El T), Scale.Small G (J t)› (x i))) (Plot.app (hA J_1) a))
    (hU := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_1) (Plot.app (hJ J_1) a)) (plot_proof fun i => ‹∀ (t : NSA.Obj.El T), Scale.Small G (J t)› (x i))) (plot_fun fun J_2 r x_1 a_1 =>
                Plot.app (hA J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) (Plot.app (hU J_1) a)) (hy := by exact fun I => hx I) (fun t => Hom.codiag (J t) (A t))
    (fun t => pi (U t)) x (fun t => by rw [← join_eq (hU := by exact fun I => Plot.app (hU I) (legal_auto t I))]; exact h t)
  exact ⟨fun t i => (y t).eval i, by exact fun I => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J_2) (Plot.app (hJ J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                       (legal_ieval_const r J_2) (plot_id J_2))))) (plot_proof fun i => ‹∀ (t : NSA.Obj.El T), Scale.Small G (J t)› (x (ieval r i)))) (plot_fun fun J_3 r_1 x_2 a_2 => Plot.app (hA J_3) (Plot.app
                                       (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))))) (Plot.app (hy J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                       (plot_id J_2))))) a_1, fun t =>
    ⟨eval_mem (k t).1,(El.sum_eval _).trans (k t).2⟩⟩

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
