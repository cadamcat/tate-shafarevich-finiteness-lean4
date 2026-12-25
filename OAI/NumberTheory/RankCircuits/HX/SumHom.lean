-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Sum

/-!
# Morphism sums and biproducts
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


def Hom.sum (f : I → (X ⟶ₕ Y)) : X ⟶ₕ Y :=
  (Hom.codiag I Y).comp (pi f)

scoped notation3 "∑ₕ " (...) ", " r:67:(scoped f => Hom.sum f) => r

namespace Hom
open Obj

theorem legal_sum : Legal (@sum G kx C) := by unfold sum; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))
                                                (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.asLegal a_3 J_5)
                                                (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app
                                                (Plot.app (Plot.app (legal_codiag J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_4)

variable {f g : I → (X ⟶ₕ Y)}

@[simp] theorem sum_apply [s.q.Small I] {x : X.El s} (hf : Legal f) :
    (∑ₕ i, f i) x = ∑ₑ i, f i x := by
  rw [sum,comp_apply,pi_apply (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (hf J) a)]; rfl

theorem sum_congr (h : ∀ i, f i = g i) : (∑ₕ i, f i) = ∑ₕ i, g i :=
  congrArg sum (funext h)

@[simp] theorem sum_zero : (∑ₕ _ : I, (0 : X ⟶ₕ Y)) = 0 := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a => legal_auto 0 J)) (Eq.trans (El.sum.congr_simp (fun i => apply 0 p4_2) (fun i => 0) (funext
    fun i => zero_apply p4_2)) El.sum_zero))) (zero_apply p4_2)) (eq_self 0)))

theorem sum_add (hf : Legal f) (hg : Legal g) :
    (∑ₕ i, (f i + g i)) = (∑ₕ i, f i) + ∑ₕ i, g i := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_add J) (legal_auto X J)) (legal_auto Y J))
    (Plot.app (hf J) a)) (Plot.app (hg J) a))) (Eq.trans (El.sum.congr_simp (fun i => apply (f i + g i) p4_2) (fun i => apply (f i) p4_2 + apply (g i) p4_2) (funext fun i => add_apply (f i) (g i) p4_2)) (El.sum_add (_root_.id fun I_1 =>
    plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)) (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app
    (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hg J) a)) (legal_auto p4_2 J)))))) (Eq.trans (add_apply (sum fun i => f i) (sum fun i => g i) p4_2) (_root_.congr (congrArg HAdd.hAdd (sum_apply (_root_.id
    fun I => hf I))) (sum_apply (_root_.id fun I => hg I))))) (eq_self ((El.sum fun i => apply (f i) p4_2) + El.sum fun i => apply (g i) p4_2))))

theorem sum_neg (hf : Legal f) :
    (∑ₕ i, -f i) = -(∑ₕ i, f i) := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_neg J) (legal_auto X J)) (legal_auto Y J)) (Plot.app
    (hf J) a))) (Eq.trans (El.sum.congr_simp (fun i => apply (-f i) p4_2) (fun i => -apply (f i) p4_2) (funext fun i => neg_apply (f i) p4_2)) (El.sum_neg (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app
    (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)))))) (Eq.trans (neg_apply (sum fun i => f i) p4_2) (congrArg Neg.neg (sum_apply (_root_.id fun I => hf I))))) (eq_self (-El.sum fun i => apply
    (f i) p4_2))))


theorem sum_sub (hf : Legal f) (hg : Legal g) :
    (∑ₕ i, (f i - g i)) = (∑ₕ i, f i) - ∑ₕ i, g i := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto Y J))
    (Plot.app (hf J) a)) (Plot.app (hg J) a))) (Eq.trans (El.sum.congr_simp (fun i => apply (f i - g i) p4_2) (fun i => apply (f i) p4_2 - apply (g i) p4_2) (funext fun i => sub_apply (f i) (g i) p4_2)) (El.sum_sub (_root_.id fun I_1 =>
    plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)) (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app
    (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hg J) a)) (legal_auto p4_2 J)))))) (Eq.trans (sub_apply (sum fun i => f i) (sum fun i => g i) p4_2) (_root_.congr (congrArg HSub.hSub (sum_apply (_root_.id
    fun I => hf I))) (sum_apply (_root_.id fun I => hg I))))) (eq_self ((El.sum fun i => apply (f i) p4_2) - El.sum fun i => apply (g i) p4_2))))

theorem sum_comp (a : Z ⟶ₕ X) (hf : Legal f) :
    (∑ₕ i, f i).comp a = ∑ₕ i, (f i).comp a := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (comp_apply (sum fun i => f i) a p4_2) (sum_apply (_root_.id fun I => hf I)))) (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a_1 =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto Z J)) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a_1)) (legal_auto a J))) (El.sum.congr_simp (fun i => apply (comp (f i) a) p4_2) (fun i => apply
    (f i) (apply a p4_2)) (funext fun i => comp_apply (f i) a p4_2)))) (eq_self (El.sum fun i => apply (f i) (apply a p4_2)))))

theorem comp_sum (b : Y ⟶ₕ Z) (hf : Legal f) :
    b.comp (∑ₕ i, f i) = ∑ₕ i, b.comp (f i) := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (comp_apply b (sum fun i => f i) p4_2) (Eq.trans (congrArg (apply b) (sum_apply (_root_.id fun I => hf I))) (apply_sum b (_root_.id fun I_1 =>
    plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hf J) a)) (legal_auto p4_2 J)))))) (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Y J)) (legal_auto Z J)) (legal_auto b J)) (Plot.app (hf J) a))) (El.sum.congr_simp (fun i => apply (comp b (f i)) p4_2) (fun i => apply b (apply
    (f i) p4_2)) (funext fun i => comp_apply b (f i) p4_2)))) (eq_self (El.sum fun i => apply b (apply (f i) p4_2)))))

theorem sum_comm {J : NSA.Obj.{0}} [G.Small J] {a : I → J → (X ⟶ₕ Y)}
    (ha : Legal a) :
    (∑ₕ i, ∑ₕ j, a i j) = ∑ₕ j, ∑ₕ i, a i j := by
  have p4h1 : Legal (fun i => ∑ₕ j, a i j) := legal_fun fun K x hx => Legal.map ((((legal_sum.app (legal_auto J)).app (fun _ => plot_proof fun _ => ‹G.Small J›)).app (legal_auto X)).app (legal_auto Y)) (Legal.map ha hx)
  have p4h3 : Legal (fun j => ∑ₕ i, a i j) := legal_fun fun K x hx => Legal.map ((((legal_sum.app (legal_auto I)).app (fun _ => plot_proof fun _ => ‹G.Small I›)).app (legal_auto X)).app (legal_auto Y)) (plot_fun fun J₂ r y hy => Plot.app
    (Plot.app (ha J₂) hy) (hx.reindex r))
  have p4h2 : ∀ i, Legal (fun j => a i j) := fun i => by
    with_unfolding_all exact fun I_1 => (Plot.app (ha I_1) (legal_auto i I_1) :)
  have p4h4 : ∀ j, Legal (fun i => a i j) := fun j => by
    with_unfolding_all exact fun I_1 => plot_fun fun J_1 r x a_1 => (Plot.app (Plot.app (ha J_1) a_1 :) (legal_auto j J_1) :)
  ext; simp (disch := (try unfold autoParam); with_unfolding_all first | assumption | exact p4h2 _ | exact p4h4 _); rw [El.sum_comm
    (hx := by rename_i p4_1 p4_2 p4_3; exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_fun fun J_2 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J_2) (legal_auto X J_2)) (legal_auto Y J_2)) (Plot.app (Plot.app (ha J_2)
                (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) a_2)) (legal_auto p4_3 J_2))]

theorem sum_eq_single (i : I) (h : ∀ j, j ≠ i → f j = 0) :
    (∑ₕ j, f j) = f i := by
  classical
  have hf : Legal f := by
    rw [show f = fun j => if j = i then f i else 0 by
      funext j; split; · subst j; rfl
      exact h _ ‹_›]
    exact fun I_1 =>
            plot_fun fun J r x a =>
              plot_ite
                (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a) (legal_auto i J))
                (legal_auto (f i) J) (legal_auto 0 J)
  ext
  rw [sum_apply (hf := by exact fun I => hf I),El.sum_eq_single i]
  intro j hj; simp [h j hj]


@[simp] theorem sum_ite_eq [DecidableEq I] (i : I) (f : I → (X ⟶ₕ Y)) :
    (∑ₕ j, if j = i then f j else 0) = f i := by
  rw [sum_eq_single i (by simp +contextual),if_pos rfl]

@[simp] theorem sum_ite_eq' [DecidableEq I] (i : I) (f : I → (X ⟶ₕ Y)) :
    (∑ₕ j, if i = j then f j else 0) = f i := by
  rw [sum_eq_single i (by intro j h; simp [Ne.symm h]),if_pos rfl]

theorem sum_single_eval (A : I → C.Obj) (hA : Legal A) :
    (∑ₕ i, (single A i).comp (eval A i)) = id _ := by
  ext x : 1
  exact of_eq_true
          (Eq.trans
            (_root_.congr
              (congrArg Eq
                (Eq.trans
                  (sum_apply
                    (_root_.id fun I_1 =>
                      plot_fun fun J r x a =>
                        Plot.app
                          (Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (legal_comp J) (legal_auto (Obj.pi fun i => A i) J))
                                (Plot.app (hA J) a))
                              (legal_auto (Obj.pi fun i => A i) J))
                            (Plot.app
                              (Plot.app
                                (Plot.app (Plot.app (legal_single J) (legal_auto I J))
                                  (plot_proof fun i => ‹Scale.Small G I›))
                                (hA J))
                              a))
                          (Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (legal_eval J) (legal_auto I J))
                                (plot_proof fun i => ‹Scale.Small G I›))
                              (hA J))
                            a)))
                  (Eq.trans
                    (Eq.trans
                      (El.sum.congr_simp (fun i => apply (comp (single A i) (eval A i)) x)
                        (fun i => apply (single A i) (El.eval x i))
                        (funext fun i => comp_apply (single A i) (eval A i) x))
                      (El.sum_single (_root_.id fun I => hA I)
                        (_root_.id fun I_1 =>
                          Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (El.legal_eval I_1) (legal_auto I I_1))
                                (plot_proof fun i => ‹Scale.Small G I›))
                              (hA I_1))
                            (legal_auto x I_1))))
                    (El.pi_eta x))))
              (id_apply x))
            (eq_self x))

theorem pi_left_ext {f g : (Πₕ i, A i) ⟶ₕ X}
    (h : ∀ i, f.comp (single A i) = g.comp (single A i))
    (hA : Legal A) : f = g := by
  ext x
  rw [← El.sum_single_eval (hA := by exact fun I => hA I) x, apply_sum (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J))
                                                                                   (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) (legal_auto x J)) a)) f, apply_sum
    (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J)
                (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J))
    (legal_auto x J)) a)) g]
  apply El.sum_congr
  intro i; rw [← comp_apply,h,comp_apply]

def copi (f : ∀ i, A i ⟶ₕ X) : (Πₕ i, A i) ⟶ₕ X :=
  ∑ₕ i, (f i).comp (eval A i)

theorem legal_copi : Legal (@copi G kx C) := by unfold copi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                  (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.app (Plot.app
                                                  (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                  (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.asLegal a_3 J_5)
                                                  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                  (legal_ieval_const r_3 J_4) (plot_id J_4))))) (plot_fun fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pi J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) a))) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5))
  (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5))) a_5)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal a_3 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))


theorem copi_apply [s.q.Small I] {f : ∀ i, A i ⟶ₕ X} {x : (Πₕ i, A i).El s}
    (hA : Legal A) (hf : Legal f) :
    copi f x = ∑ₑ i, f i (x.eval i) := by exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (sum_apply (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto
      (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (legal_auto X J)) (Plot.app (hf J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a))) (El.sum.congr_simp
      (fun i => apply (comp (f i) (eval A i)) x) (fun i => apply (f i) (El.eval x i)) (funext fun i => comp_apply (f i) (eval A i) x)))) (El.sum fun i => apply (f i) (El.eval x i))) (eq_self (El.sum fun i => apply (f i) (El.eval x i))))

@[simp] theorem copi_comp_single {f : ∀ i, A i ⟶ₕ X} {i : I}
    (hA : Legal A) (hf : Legal f) :
    (copi f).comp (single A i) = f i := by
  ext; rw [comp_apply,copi_apply (hA := by exact fun I => hA I) (hf := by exact fun I => hf I),El.sum_eq_single i, eval_single_self (hA := by exact fun I => hA I)]
  intro j h; rw [eval_single_of_ne (hA := by exact fun I => hA I) h,apply_zero]

@[simp] theorem copi_single {f : ∀ i, A i ⟶ₕ X} {i : I} {x : (A i).El s}
    (hA : Legal A) (hf : Legal f) :
    copi f (single A i x) = f i x := by rw [← comp_apply,copi_comp_single (hA := by exact fun I => hA I) (hf := by exact fun I => hf I)]

theorem copi_eta (f : (Πₕ i, A i) ⟶ₕ X) (hA : Legal A) :
    copi (fun i => f.comp (single A i)) = f :=
  pi_left_ext (hA := by exact fun I => hA I) (fun _ => copi_comp_single (hA := by exact fun I => hA I)
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto X J)) (legal_auto f J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) ..)

theorem copi_comp_pi {f : ∀ i, A i ⟶ₕ Y} {g : ∀ i, X ⟶ₕ A i}
    (hA : Legal A) (hf : Legal f) (hg : Legal g) :
    (copi f).comp (pi g) = ∑ₕ i, (f i).comp (g i) := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (comp_apply (copi f) (pi g) p4_2) (Eq.trans (copi_apply (_root_.id fun I => hA I) (_root_.id fun I => hf I)) (El.sum.congr_simp (fun i => apply
    (f i) (El.eval (apply (pi g) p4_2) i)) (fun i => apply (f i) (apply (g i) p4_2)) (funext fun i => congrArg (apply (f i)) (eval_pi (_root_.id fun I => hA I) (_root_.id fun I => hg I))))))) (Eq.trans (sum_apply (_root_.id fun I_1 =>
    plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (Plot.app (hA J) a)) (legal_auto Y J)) (Plot.app (hf J) a)) (Plot.app (hg J) a))) (El.sum.congr_simp (fun i => apply (comp (f i)
    (g i)) p4_2) (fun i => apply (f i) (apply (g i) p4_2)) (funext fun i => comp_apply (f i) (g i) p4_2)))) (eq_self (El.sum fun i => apply (f i) (apply (g i) p4_2)))))


@[simp] theorem block_single {f : ∀ i, A i ⟶ₕ B i} {i : I} {x : (A i).El s}
    (hA : Legal A) (hB : Legal B) (hf : Legal f) :
    block f (single A i x) = single B i (f i x) := by
  have e : (block f).comp (single A i) = (single B i).comp (f i) := by
    ext y j; rw [comp_apply,comp_apply,eval_block (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hg := by exact fun I => hf I)]
    by_cases h : j = i
    · subst j; rw [eval_single_self (hA := by exact fun I => hA I),eval_single_self (hA := by exact fun I => hB I)]
    · rw [eval_single_of_ne (hA := by exact fun I => hA I) h,eval_single_of_ne (hA := by exact fun I => hB I) h,apply_zero]
  rw [← comp_apply,e,comp_apply]

end Hom
end OAI.NumberTheory.RankCircuits.HX
