-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.DescPi

/-!
# Element sums
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

variable {I : NSA.Obj.{0}}

def Obj.El.sum [s.q.Small I] (x : I → X.El s) : X.El s :=
  have := s.small I
  Hom.codiag I X (pi x)

scoped notation3 "∑ₑ " (...) ", " r:67:(scoped f => Obj.El.sum f) => r

namespace Obj.El

theorem legal_sum : Legal (@sum G kx C s) := by unfold sum; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                  (Hom.legal_apply J_3) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                  (plot_id J_3))))) (plot_proof fun i => Obs.small s (x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_4 r_3 x_4 a_4 => Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4)
                                                  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_codiag J_3) (Plot.app
                                                  (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_proof fun i => Obs.small s (x_1 (ieval r_1 (ieval r_2 i)))))
                                                  (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_pi J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (plot_proof fun i => Obs.small s (x_1 (ieval r_1 (ieval r_2 i)))))
  (plot_fun fun J_4 r_3 x_4 a_4 => Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
  (plot_proof fun i => x_2 (ieval r_2 i))) a_3)

variable [s.q.Small I] {x y : I → X.El s}

@[simp] theorem sum_eval [G.Small I] (x : (Πₕ _ : I, X).El s) :
    (∑ₑ i, x.eval i) = Hom.codiag I X x := by simp [sum]

theorem sum_congr (h : ∀ i, x i = y i) : (∑ₑ i, x i) = ∑ₑ i, y i :=
  congrArg sum (funext h)

@[simp] theorem sum_zero : (∑ₑ _ : I, (0 : X.El s)) = 0 := by simp [sum]

theorem sum_add (hx : Legal x) (hy : Legal y) :
    (∑ₑ i, (x i + y i)) = (∑ₑ i, x i) + ∑ₑ i, y i := by
  have := s.small I
  simp only [sum, ← Hom.apply_add]
  exact congrArg _ (pi_ext (by exact of_eq_true (Eq.trans (forall_congr fun i => Eq.trans (congr (congrArg Eq (eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app
    (Plot.app (legal_add J) (legal_auto X J)) (Plot.app (hx J) a)) (Plot.app (hy J) a)))) (Eq.trans (eval_add (pi fun i => x i) (pi fun i => y i) i) (congr (congrArg HAdd.hAdd (eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
    (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (hx J) a))) (eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => Plot.app (hy J) a))))) (eq_self (x i + y i))) (implies_true
    (NSA.Obj.El I)))))


theorem sum_neg (hx : Legal x) :
    (∑ₑ i, -x i) = -(∑ₑ i, x i) := by
  have := s.small I
  simp only [sum, ← Hom.apply_neg]
  exact congrArg _ (pi_ext (by exact of_eq_true (Eq.trans (forall_congr fun i => Eq.trans (congr (congrArg Eq (eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app
    (legal_neg J) (legal_auto X J)) (Plot.app (hx J) a)))) (Eq.trans (eval_neg (pi fun i => x i) i) (congrArg Neg.neg (eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app
    (hx J) a))))) (eq_self (-x i))) (implies_true (NSA.Obj.El I)))))

theorem sum_sub (hx : Legal x) (hy : Legal y) :
    (∑ₑ i, (x i - y i)) = (∑ₑ i, x i) - ∑ₑ i, y i := by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (sum.congr_simp (fun i => x i - y i) (fun i => x i + -y i)
                      (funext fun i => sub_eq_add_neg (x i) (y i)))
                    (sum_add (id fun I => hx I)
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app (Plot.app (legal_neg J) (legal_auto X J)) (Plot.app (hy J) a))))
                  (congrArg (HAdd.hAdd (sum fun i => x i)) (sum_neg (id fun I => hy I)))))
              (sub_eq_add_neg (sum fun i => x i) (sum fun i => y i)))
            (eq_self ((sum fun i => x i) + -sum fun i => y i)))

theorem sum_eq_single (i : I) (h : ∀ j, j ≠ i → x j = 0) :
    (∑ₑ j, x j) = x i := by
  have := s.small I
  simp only [sum]
  have k : pi x = Hom.single (fun _ => X) i (x i) := by
    apply pi_eq
    intro j
    by_cases hj : j = i
    · subst j; rw [Hom.eval_single_self (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]
    · rw [Hom.eval_single_of_ne (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) hj,h j hj]
  rw [k,Hom.codiag_single]

@[simp] theorem sum_ite_eq [DecidableEq I] (i : I) (f : I → X.El s) :
    (∑ₑ j, if j = i then f j else 0) = f i := by
  rw [sum_eq_single i (by simp +contextual),if_pos rfl]


@[simp] theorem sum_ite_eq' [DecidableEq I] (i : I) (f : I → X.El s) :
    (∑ₑ j, if i = j then f j else 0) = f i := by
  rw [sum_eq_single i (by intro j h; simp [Ne.symm h]),if_pos rfl]

theorem sum_view {p : I → C.Pin s X.wire} {k : ∀ i, p i ∈ₕ X.num}
    (hp : Legal p) :
    (∑ₑ i, X.view (p i) (k i)) = X.view (∑ₚ i, p i) (Zone.sum_mem k hp) := by
  have := s.small I
  simp only [sum]
  rw [pi_view (hX := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hp := by exact fun I => hp I) p k]
  simp [Hom.codiag, Pin.sum]

@[simp] theorem fst_sum {z : I → (X ×ₕ Y).El s} (hz : Legal z) :
    (∑ₑ i, z i).fst = ∑ₑ i, (z i).fst := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hz
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans (congrArg fst (sum_view (id fun I => hp I)))
                  (view.congr_simp X (Pin.fst (Pin.sum fun i => p i)) (Pin.sum fun i => Pin.fst (p i))
                    (Pin.fst_sum (id fun I => hp I))
                    (Zone.mem_prod.mp (Zone.sum_mem k (id fun I => hp I))).left)))
              (sum_view
                (id fun I_1 =>
                  plot_fun fun J r x a =>
                    Plot.app
                      (Plot.app (Plot.app (Pin.legal_fst J) (legal_auto X.wire J)) (legal_auto Y.wire J))
                      (Plot.app (hp J) a))))
            (eq_self
              (view X (Pin.sum fun i => Pin.fst (p i))
                (Pin.fst_sum (id fun I => hp I) ▸
                  (Zone.mem_prod.mp (Zone.sum_mem k (id fun I => hp I))).left))))

@[simp] theorem snd_sum {z : I → (X ×ₕ Y).El s} (hz : Legal z) :
    (∑ₑ i, z i).snd = ∑ₑ i, (z i).snd := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hz
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans (congrArg snd (sum_view (id fun I => hp I)))
                  (view.congr_simp Y (Pin.snd (Pin.sum fun i => p i)) (Pin.sum fun i => Pin.snd (p i))
                    (Pin.snd_sum (id fun I => hp I))
                    (Zone.mem_prod.mp (Zone.sum_mem k (id fun I => hp I))).right)))
              (sum_view
                (id fun I_1 =>
                  plot_fun fun J r x a =>
                    Plot.app
                      (Plot.app (Plot.app (Pin.legal_snd J) (legal_auto X.wire J)) (legal_auto Y.wire J))
                      (Plot.app (hp J) a))))
            (eq_self
              (view Y (Pin.sum fun i => Pin.snd (p i))
                (Pin.snd_sum (id fun I => hp I) ▸
                  (Zone.mem_prod.mp (Zone.sum_mem k (id fun I => hp I))).right))))


theorem sum_pair {y : I → Y.El s}
    (hx : Legal x) (hy : Legal y) :
    (∑ₑ i, (x i).pair (y i)) = (∑ₑ i, x i).pair (∑ₑ i, y i) := by
  (ext; exacts [of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (fst_sum (id fun I_1 => plot_fun fun J r x_1 a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :)
     (Plot.app (hy J) a :) :))) (sum.congr_simp (fun i => fst (pair (x i) (y i))) (fun i => x i) (funext fun i => fst_pair (x i) (y i))))) (fst_pair (sum fun i => x i) (sum fun i => y i))) (eq_self (sum fun i => x i))), of_eq_true (Eq.trans
     (congr (congrArg Eq (Eq.trans (snd_sum (id fun I_1 => plot_fun fun J r x_1 a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :) (Plot.app (hy J) a :) :)))
     (sum.congr_simp (fun i => snd (pair (x i) (y i))) (fun i => y i) (funext fun i => snd_pair (x i) (y i))))) (snd_pair (sum fun i => x i) (sum fun i => y i))) (eq_self (sum fun i => y i)))])

end Obj.El

variable [s.q.Small I]

namespace Obj.Sub

theorem sum_mem (U : X.Sub) {x : I → X.El s} (h : ∀ i, x i ∈ₕ U)
    (hx : Legal x) :
    (∑ₑ i, x i) ∈ₕ U := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  rw [El.sum_view (hp := by exact fun I => hp I), view_mem]
  exact Zone.sum_mem (hx := by exact fun I => hp I) (by simpa using h)

end Obj.Sub

theorem Hom.apply_sum (f : X ⟶ₕ Y) {x : I → X.El s}
    (hx : Legal x) :
    f (∑ₑ i, x i) = ∑ₑ i, f (x i) := by
  have h (i : I) : (x i).pair (f (x i)) ∈ₕ f.graph := by simp
  rename_i p4_1
  refine Eq.mp (?_ : Obj.Sub.contains f.graph (Obj.El.sum fun (i : NSA.Obj.El I) => Obj.El.pair (x i) (apply f (x i))) = (apply f (Obj.El.sum fun (i : NSA.Obj.El I) => x i) = Obj.El.sum fun (i : NSA.Obj.El I) => apply f (x i)))
    (?_ : Obj.Sub.contains f.graph (Obj.El.sum fun (i : NSA.Obj.El I) => Obj.El.pair (x i) (apply f (x i))))
  refine Eq.trans (?_ : Obj.Sub.contains f.graph (Obj.El.sum fun (i : NSA.Obj.El I) => Obj.El.pair (x i) (apply f (x i))) = (apply f (Obj.El.fst (Obj.El.sum fun (i : NSA.Obj.El I) => Obj.El.pair (x i) (apply f (x i)))) = Obj.El.snd
    (Obj.El.sum fun (i : NSA.Obj.El I) => Obj.El.pair (x i) (apply f (x i))))) (?_ : (apply f (Obj.El.fst (Obj.El.sum fun (i : NSA.Obj.El I) => Obj.El.pair (x i) (apply f (x i)))) = Obj.El.snd (Obj.El.sum fun (i : NSA.Obj.El I) =>
    Obj.El.pair (x i) (apply f (x i)))) = (apply f (Obj.El.sum fun (i : NSA.Obj.El I) => x i) = Obj.El.sum fun (i : NSA.Obj.El I) => apply f (x i)))
  exact propext mem_graph
  exact _root_.congr (congrArg Eq (congrArg (apply f) (Eq.trans (Obj.El.fst_sum (_root_.id fun I_1 => plot_fun fun J r x_1 a => (Plot.app (Plot.app (Plot.app (Plot.app (Obj.El.legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app
    (hx J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hx J) a :) :) :))) (Obj.El.sum.congr_simp (fun i => Obj.El.fst (Obj.El.pair (x i) (apply f
    (x i)))) (fun i => x i) (funext fun i => Obj.El.fst_pair (x i) (apply f (x i))))))) (Eq.trans (Obj.El.snd_sum (_root_.id fun I_1 => plot_fun fun J r x_1 a => (Plot.app (Plot.app (Plot.app (Plot.app (Obj.El.legal_pair J)
    (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hx J) a :) :) :))) (Obj.El.sum.congr_simp
    (fun i => Obj.El.snd (Obj.El.pair (x i) (apply f (x i)))) (fun i => apply f (x i)) (funext fun i => Obj.El.snd_pair (x i) (apply f (x i)))))
  exact Obj.Sub.sum_mem f.graph h fun I_1 => plot_fun fun J r x_1 a => (Plot.app (Plot.app (Plot.app (Plot.app (Obj.El.legal_pair J) (legal_auto X J) :) (legal_auto Y J) :) (Plot.app (hx J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_apply J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hx J) a :) :) :)

namespace Obj.El
variable {J : NSA.Obj.{0}}

@[simp] theorem eval_sum [G.Small J] {A : J → C.Obj} {x : I → (Πₕ j, A j).El s}
    {j : J} (hx : Legal x) :
    (∑ₑ i, x i).eval j = ∑ₑ i, (x i).eval j :=
  Hom.apply_sum _ hx


theorem sum_comm [s.q.Small J] {x : I → J → X.El s} (hx : Legal x) :
    (∑ₑ i, ∑ₑ j, x i j) = ∑ₑ j, ∑ₑ i, x i j := by
  have := s.small J
  calc
    _ = Hom.codiag J X (∑ₑ i, pi (x i)) := (Hom.apply_sum (hx := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_1) (legal_auto J J_1)) (plot_proof fun i => this)) (plot_fun fun J_2 r x a => legal_auto X J_2)) (plot_proof fun i => ‹Scale.Small s.q J›)) (Plot.app (hx J_1) a)) _).symm
    _ = _ := by rw [← sum_eval]; exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (sum.congr_simp (fun i => eval (sum fun i => pi (x i)) i) (fun i => sum fun i_1 => x i_1 i) (funext fun i => Eq.trans (eval_sum (id fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_1) (legal_auto J J_1)) (plot_proof fun i => this)) (plot_fun fun J_2 r x a => legal_auto X J_2)) (plot_proof fun i => ‹Scale.Small s.q J›)) (Plot.app (hx J_1) a))) (sum.congr_simp (fun i_1 => eval (pi (x i_1)) i) (fun i_1 => x i_1 i) (funext fun i_1 => eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto X J_1) (id fun I_1 => Plot.app (hx I_1) (legal_auto i_1 I_1))))))) (sum fun i => sum fun i_1 => x i_1 i)) (eq_self (sum fun i => sum fun i_1 => x i_1 i)))

variable [G.Small I] {A : I → C.Obj}

@[simp] theorem sum_single {x : ∀ i, (A i).El s}
    (hA : Legal A) (hx : Legal x) :
    (∑ₑ i, Hom.single A i (x i)) = pi x := by
  ext j
  rw [eval_sum (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J)) (Plot.app (Plot.app (Plot.app (Plot.app
                           (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (hx J) a)), eval_pi (hX := by exact fun I => hA I)
    (hx := by exact fun I => hx I), sum_eq_single j, Hom.eval_single_self (hA := by exact fun I => hA I)]
  intro i h
  rw [Hom.eval_single_of_ne (hA := by exact fun I => hA I) (Ne.symm h)]

theorem sum_single_eval (x : (Πₕ i, A i).El s)
    (hA : Legal A) :
    (∑ₑ i, Hom.single A i (x.eval i)) = x := by
  rw [sum_single (hA := by exact fun I => hA I) (hx := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hA I_1)) (legal_auto x I_1)),pi_eta]

end Obj.El

end OAI.NumberTheory.RankCircuits.HX
