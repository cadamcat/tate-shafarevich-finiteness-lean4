-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.RollOps
public import OAI.NumberTheory.RankCircuits.HX.Join

/-!
# Rolling products
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {s : Obs G}
variable {A B : kx.Wire} {X Y : C.Obj} {t u : G.R}

variable {I : NSA.Obj.{0}} {F : I → C.Obj}

namespace Obj.El

@[simp] theorem eval_roll [G.Small I] (x : (Πₕ i, F i).El s) (t : G.R) (i : I) :
    (x.roll t).eval i = (x.eval i).roll t :=
  Hom.apply_roll _ x t

theorem pi_roll [G.Small I] [s.q.Small I] {x : ∀ i, (F i).El s}
    (hF : Legal F) (hx : Legal x) :
    pi (fun i => (x i).roll t) = (pi x).roll t := by
  ext; (rename_i p4_1 p4_2 p4_3 p4_4; exact of_eq_true (Eq.trans (congr (congrArg Eq (eval_pi (id fun I => hF I) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_roll t J) (Plot.app (hF J) a)) (Plot.app (hx J) a))))
    (Eq.trans (eval_roll (pi x) t p4_4) (congrFun' (congrArg roll (eval_pi (id fun I => hF I) (id fun I => hx I))) t))) (eq_self (roll (x p4_4) t))))

theorem sum_roll [s.q.Small I] {x : I → X.El s} (hx : Legal x) :
    (∑ₑ i, (x i).roll t) = (∑ₑ i, x i).roll t := by
  have := s.small I
  simp only [sum]
  rw [pi_roll (hF := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hx := by exact fun I => hx I), Hom.apply_roll]

end Obj.El

namespace Obj.Sub

variable [G.Small I] {U : I → X.Sub}

theorem roll_join (hU : Legal U) :
    (⋁ₕ i, U i).roll t = ⋁ₕ i, (U i).roll t := by
  apply eq_of_forall_ge_iff
  exact of_eq_true
          (Eq.trans
            (forall_congr fun c =>
              Eq.trans
                (congr
                  (congrArg Iff (Eq.trans (propext roll_le) (propext (join_le_iff (id fun I => hU I)))))
                  (Eq.trans
                    (propext
                      (join_le_iff
                        (id fun I_1 =>
                          plot_fun fun J r x a =>
                            (Plot.app
                                (Plot.app (Plot.app (legal_roll J) (legal_auto X J) :)
                                    (Plot.app (hU J) a :) :)
                                (legal_auto t J) :))))
                    (forall_congr fun i => propext roll_le)))
                (iff_self (∀ (i : NSA.Obj.El I), U i ≤ back c t)))
            (implies_true (Obj.Sub X)))

theorem back_meet (hU : Legal U) :
    (⋀ₕ i, U i).back t = ⋀ₕ i, (U i).back t := by
  ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext mem_back) (propext (mem_meet (id fun I => hU I))))) (Eq.trans (propext (mem_meet (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app
    (Plot.app (legal_back J) (legal_auto X J) :) (Plot.app (hU J) a :) :) (legal_auto t J) :)))) (forall_congr fun i => propext mem_back))) (iff_self (∀ (i : NSA.Obj.El I), contains (U i) (El.roll p4_3 t)))))


variable {V : ∀ i, (F i).Sub}

theorem roll_pi (hF : Legal F) (hV : Legal V) :
    (pi V).roll t = pi (fun i => (V i).roll t) := by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans (congrFun' (congrArg roll (pi_eq_join (id fun I => hF I) (id fun I => hV I))) t)
                  (roll_join
                    (id fun I_1 =>
                      plot_fun fun J r x a =>
                        Plot.app
                          (Plot.app
                            (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hF J) a))
                              (legal_auto (Obj.pi fun j => F j) J))
                            (Plot.app
                              (Plot.app
                                (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J))
                                  (plot_proof fun i => ‹Scale.Small G I›))
                                (hF J))
                              a))
                          (Plot.app (hV J) a)))))
              (Eq.trans
                (pi_eq_join (id fun I => hF I)
                  (id fun I_1 =>
                    plot_fun fun J r x a =>
                      Plot.app (Plot.app (Plot.app (legal_roll J) (Plot.app (hF J) a)) (Plot.app (hV J) a))
                        (legal_auto t J)))
                (join.congr_simp (fun i => Hom.image (Hom.single F i) (roll (V i) t))
                  (fun i => roll (Hom.image (Hom.single F i) (V i)) t)
                  (funext fun i => Hom.image_roll (Hom.single F i) (V i) t))))
            (eq_self (join fun i => roll (Hom.image (Hom.single F i) (V i)) t)))

theorem back_pi (hF : Legal F) (hV : Legal V) :
    (pi V).back t = pi (fun i => (V i).back t) := by
  ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext mem_back) (Eq.trans (propext (mem_pi (id fun I => hF I) (id fun I => hV I))) (forall_congr fun i => congrArg (contains (V i))
    (El.eval_roll p4_3 t i))))) (Eq.trans (propext (mem_pi (id fun I => hF I) (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (legal_back J) (Plot.app (hF J) a :) :) (Plot.app (hV J) a :) :) (legal_auto t J) :))))
    (forall_congr fun i => propext mem_back))) (iff_self (∀ (i : NSA.Obj.El I), contains (V i) (El.roll (El.eval p4_3 i) t)))))

end Obj.Sub

variable [G.Small I]

namespace Obj

theorem rollIm_pi (hF : Legal F) :
    (Πₕ i, F i).rollIm t = Sub.pi (fun i => (F i).rollIm t) := by
  rw [rollIm, ← Sub.pi_top (hA := by exact fun I => hF I), Sub.roll_pi (hF := by exact fun I => hF I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hF J) a))]; rfl

theorem rollKer_pi (hF : Legal F) :
    (Πₕ i, F i).rollKer t = Sub.pi (fun i => (F i).rollKer t) := by
  rw [rollKer, ← Sub.pi_bot, Sub.back_pi (hF := by exact fun I => hF I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_bot J) (Plot.app (hF J) a))]; rfl

end Obj
end OAI.NumberTheory.RankCircuits.HX
