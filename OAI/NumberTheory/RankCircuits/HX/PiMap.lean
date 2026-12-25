-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Meet

/-!
# Maps into hyperproducts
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


namespace Hom
open Obj

def piGraph (f : ∀ i, X ⟶ₕ A i) : (X ×ₕ Πₕ i, A i).Sub :=
  ⋀ₕ i, ((id X).prod (eval A i)).preimage (f i).graph

theorem legal_piGraph : Legal (@piGraph G kx C) := by unfold piGraph; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                        Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                        (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.app
                                                        (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app
                                                        (legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                        (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app
                                                        (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)))) (plot_fun fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app
  (Plot.app (legal_preimage J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))
  (Plot.app (Plot.app (Plot.app (legal_pi J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6)
  (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) a)))) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5))) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))
  (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.app (legal_pi J_5) (Plot.app
  (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
  (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6))))) a))) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5)) (Plot.app (legal_id J_5) (Plot.app
  (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_5) (Plot.app
  (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
  (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))) (Plot.app (Plot.app
  (Plot.app (legal_graph J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.asLegal a_3 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a_5)))

variable {f : ∀ i, X ⟶ₕ A i}

theorem mem_piGraph [s.q.Small I] {x : X.El s} {y : (Πₕ i, A i).El s}
    (hA : Legal A) (hf : Legal f) :
    x.pair y ∈ₕ piGraph f ↔ ∀ i, f i x = y.eval i := by
  rename_i p4_1 p4_2
  refine of_eq_true (?_ : (Sub.contains (piGraph f) (El.pair x y) ↔ ∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i) = True)
  refine Eq.trans (?_ : (Sub.contains (piGraph f) (El.pair x y) ↔ ∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i) = ((∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i) ↔ ∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i))
    (?_ : ((∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i) ↔ ∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i) = True)
  refine congrFun' (?_ : Iff (Sub.contains (piGraph f) (El.pair x y)) = Iff (∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i)) (∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i)
  refine congrArg Iff (?_ : Sub.contains (Sub.meet fun (i : NSA.Obj.El I) => preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y) = ∀ (a : NSA.Obj.El I), apply (f a) x = El.eval y a)
  refine Eq.trans (?_ : Sub.contains (Sub.meet fun (i : NSA.Obj.El I) => preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y) = ∀ (i : NSA.Obj.El I), Sub.contains (preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y))
    (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (preimage (prod (id X) (eval A a)) (f a).graph) (El.pair x y)) = ∀ (a : NSA.Obj.El I), apply (f a) x = El.eval y a)
  exact propext (Sub.mem_meet (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_preimage J) (legal_auto (Obj.prod X (pi fun i => A i)) J) :) (Plot.app (Plot.app (Obj.legal_prod J)
    (legal_auto X J) :) (Plot.app (hA J) a :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (legal_auto X J) :) (legal_auto X J) :) (legal_auto (pi fun i => A i) J) :) (Plot.app (hA J) a :) :) (legal_auto
    (id X) J) :) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J) :) (plot_proof fun i => p4_1) :) (hA J) :) a :) :) :) (Plot.app (Plot.app (Plot.app (legal_graph J) (legal_auto X J) :) (Plot.app (hA J) a :) :)
    (Plot.app (hf J) a :) :) :)))
  refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), Sub.contains (preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y) = (apply (f i) x = El.eval y i))
  intro i
  refine Eq.trans (?_ : Sub.contains (preimage (prod (id X) (eval A i)) (f i).graph) (El.pair x y) = Sub.contains (f i).graph (apply (prod (id X) (eval A i)) (El.pair x y))) (?_ : Sub.contains (f i).graph (apply (prod (id X) (eval A i))
    (El.pair x y)) = (apply (f i) x = El.eval y i))
  exact propext mem_preimage
  refine Eq.trans (?_ : Sub.contains (f i).graph (apply (prod (id X) (eval A i)) (El.pair x y)) = (apply (f i) (El.fst (El.pair x (El.eval y i))) = El.snd (El.pair x (El.eval y i)))) (?_ : (apply (f i) (El.fst (El.pair x
    (El.eval y i))) = El.snd (El.pair x (El.eval y i))) = (apply (f i) x = El.eval y i))
  refine Eq.trans (?_ : Sub.contains (f i).graph (apply (prod (id X) (eval A i)) (El.pair x y)) = Sub.contains (f i).graph (El.pair x (El.eval y i))) (?_ : Sub.contains (f i).graph (El.pair x (El.eval y i)) = (apply (f i) (El.fst (El.pair x
    (El.eval y i))) = El.snd (El.pair x (El.eval y i))))
  exact congrArg (Sub.contains (f i).graph) (Eq.trans (prod_apply (id X) (eval A i) (El.pair x y)) (_root_.congr (congrArg El.pair (Eq.trans (congrArg (apply (id X)) (El.fst_pair x y)) (id_apply x))) (congrArg (apply (eval A i))
    (El.snd_pair x y))))
  exact propext mem_graph
  exact _root_.congr (congrArg Eq (congrArg (apply (f i)) (El.fst_pair x (El.eval y i)))) (El.snd_pair x (El.eval y i))
  exact iff_self (∀ (i : NSA.Obj.El I), apply (f i) x = El.eval y i)

theorem isGraph_piGraph (hA : Legal A) (hf : Legal f) :
    (piGraph f).IsGraph ⊤ where
  total x := ⟨El.pi (fun i => f i x), by (rename_i p4_1; refine of_eq_true (?_ : Sub.contains (piGraph f) (El.pair x (El.pi fun (i : NSA.Obj.El I) => apply (f i) x)) = True); refine Eq.trans (?_ : Sub.contains (piGraph f) (El.pair x (El.pi
                                            fun (i : NSA.Obj.El I) => apply (f i) x)) = ∀ (i : NSA.Obj.El I), apply (f i) x = El.eval (El.pi fun (i : NSA.Obj.El I) => apply (f i) x) i) (?_ : (∀ (a : NSA.Obj.El I), apply (f a) x = El.eval
                                            (El.pi fun (i : NSA.Obj.El I) => apply (f i) x) a) = True); exact propext (mem_piGraph (fun I => hA I) fun I => hf I); exact Eq.trans (forall_congr fun i => Eq.trans (congrArg (Eq (apply (f i) x))
                                            (El.eval_pi (_root_.id fun I => hA I) (_root_.id fun I_1 => plot_fun fun J r x_1 a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J) :) (Plot.app (hA J) a :) :) (Plot.app
                                            (hf J) a :) :) (legal_auto x J) :)))) (eq_self (apply (f i) x))) (implies_true (NSA.Obj.El I)))⟩
  single := by
    intro x y z hy hz; rw [mem_piGraph hA hf] at hy hz
    ext i; rw [← hy, ← hz]

open Classical in
/-- Map into a product. -/
def pi (f : ∀ i, X ⟶ₕ A i) : X ⟶ₕ Πₕ i, A i :=
  if h : Legal A ∧ Legal f then (piGraph f).toHom (isGraph_piGraph h.1 h.2) else 0

set_option maxHeartbeats 4000000 in
theorem legal_pi : Legal (@pi G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj C), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → HX.Obj C), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → Hom (x_2 i) (x_3 i i_1)), Plot x_4 → Plot fun i => pi (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun
    fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)
    (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j))
    (Plot.reindex a_3 r_3) x_4 a_4
  refine fun T I hI m hm X hX A hA f hf => (?_ : Plot fun i => pi (f i))
  simp only [pi, dif_pos (And.intro (hA.legal _) (hf.legal _))]
  exact Plot.app
          (Plot.app
            (Plot.app (Plot.app (Sub.legal_toHom T) hX)
              (Plot.app
                (Plot.app (Plot.app (Obj.legal_pi T) hI) (plot_proof fun (i : NSA.Obj.El ↑T) => m i))
                (plot_fun
                  fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑T))
                    (x : (j : NSA.Obj.El ↑J) → NSA.Obj.El (I (ieval r j))) (a : Plot x) =>
                  Plot.app (Plot.app (Plot.asLegal hA J) (Plot.app (legal_ieval_const r J) (plot_id J)))
                    a)))
            (Plot.app
              (Plot.app
                (Plot.app
                  (Plot.app (Plot.app (legal_piGraph T) hI) (plot_proof fun (i : NSA.Obj.El ↑T) => m i)) hX)
                hA)
              hf))
          (plot_proof fun (i : NSA.Obj.El ↑T) =>
            (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} [Scale.Small G I] {X : HX.Obj C}
                  {A : NSA.Obj.El I → HX.Obj C} (f : (i : NSA.Obj.El I) → Hom X (A i))
                  (h : Legal A ∧ Legal f) =>
                isGraph_piGraph h.left h.right)
              (f i) ⟨Plot.legal hA i, Plot.legal hf i⟩)


theorem graph_pi (hA : Legal A) (hf : Legal f) :
    (pi f).graph = piGraph f := by
  rw [pi, dif_pos ⟨hA,hf⟩]
  rfl

@[simp] theorem eval_comp_pi {i : I}
    (hA : Legal A) (hf : Legal f) :
    (eval A i).comp (pi f) = f i := by
  ext x
  have hx : x.pair (pi f x) ∈ₕ (pi f).graph := by simp
  rw [graph_pi (hA := by exact fun I => hA I) (hf := by exact fun I => hf I), mem_piGraph hA hf] at hx
  simpa using (hx i).symm

@[simp] theorem eval_pi {x : X.El s} {i : I}
    (hA : Legal A) (hf : Legal f) :
    (pi f x).eval i = f i x := by
  rw [← eval_apply, ← comp_apply, eval_comp_pi (hA := by exact fun I => hA I) (hf := by exact fun I => hf I)]

theorem pi_apply [s.q.Small I] {x : X.El s}
    (hA : Legal A) (hf : Legal f) :
    pi f x = El.pi (fun i => f i x) := by
  ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (eval_pi (_root_.id fun I => hA I) (_root_.id fun I => hf I))) (El.eval_pi (_root_.id fun I => hA I) (_root_.id fun I_1 => plot_fun fun J r x_1 a =>
    Plot.app (Plot.app (Plot.app (Plot.app (legal_apply J) (legal_auto X J)) (Plot.app (hA J) a)) (Plot.app (hf J) a)) (legal_auto x J)))) (eq_self (apply (f p4_3) x))))

theorem pi_ext {f g : X ⟶ₕ Πₕ i, A i}
    (h : ∀ i, (eval A i).comp f = (eval A i).comp g) : f = g := by
  ext x i
  simpa using congrArg (fun k => k x) (h i)

theorem pi_eta (f : X ⟶ₕ Πₕ i, A i) (hA : Legal A) :
    pi (fun i => (eval A i).comp f) = f := by
  ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (eval_pi (_root_.id fun I => hA I) (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J)
    (legal_auto X J)) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (legal_auto f J))) (comp_apply
    (eval A p4_3) f p4_2))) (El.eval (apply f p4_2) p4_3)) (eq_self (El.eval (apply f p4_2) p4_3))))


/-- Coordinatewise (block diagonal) map. -/
def block (f : ∀ i, A i ⟶ₕ B i) : (Πₕ i, A i) ⟶ₕ (Πₕ i, B i) :=
  pi fun i => (f i).comp (eval A i)

theorem legal_block : Legal (@block G kx C) := by unfold block; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                    (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.app (Plot.app
                                                    (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                    (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.asLegal a_2 J_5)
                                                    (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
                                                    (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_fun fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_5) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pi J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.asLegal a_2 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) a))) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5))
  (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a_5)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3
  (ieval r_4 i)))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) a_5))

section

variable {g : ∀ i, A i ⟶ₕ B i}

@[simp] theorem eval_block {x : (Πₕ i, A i).El s} {i : I}
    (hA : Legal A) (hB : Legal B) (hg : Legal g) :
    (block g x).eval i = g i (x.eval i) := by exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (eval_pi (_root_.id fun I => hB I) (_root_.id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hg J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›))
      (hA J)) a))) (comp_apply (g i) (eval A i) x))) (apply (g i) (El.eval x i))) (eq_self (apply (g i) (El.eval x i))))

theorem preimage_block_pi {V : ∀ i, (B i).Sub}
    (hA : Legal A) (hB : Legal B)
    (hg : Legal g) (hV : Legal V) :
    (block g).preimage (Sub.pi V) = Sub.pi fun i => (g i).preimage (V i) := by
  ext; (rename_i p4_1 p4_2; refine of_eq_true (?_ : (Sub.contains (preimage (block g) (Sub.pi V)) p4_2 ↔ Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => preimage (g i) (V i)) p4_2) = True); refine Eq.trans (?_ : (Sub.contains (preimage
          (block g) (Sub.pi V)) p4_2 ↔ Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => preimage (g i) (V i)) p4_2) = ((∀ (i : NSA.Obj.El I), Sub.contains (V i) (apply (g i) (El.eval p4_2 i))) ↔ ∀ (i : NSA.Obj.El I), Sub.contains (V i) (apply
          (g i) (El.eval p4_2 i)))) (?_ : ((∀ (i : NSA.Obj.El I), Sub.contains (V i) (apply (g i) (El.eval p4_2 i))) ↔ ∀ (i : NSA.Obj.El I), Sub.contains (V i) (apply (g i) (El.eval p4_2 i))) = True); refine _root_.congr (?_ : Iff
          (Sub.contains (preimage (block g) (Sub.pi V)) p4_2) = Iff (∀ (i : NSA.Obj.El I), Sub.contains (V i) (apply (g i) (El.eval p4_2 i)))) (?_ : Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => preimage (g i)
          (V i)) p4_2 = ∀ (a : NSA.Obj.El I), Sub.contains (V a) (apply (g a) (El.eval p4_2 a))); refine congrArg Iff (?_ : Sub.contains (preimage (block g) (Sub.pi V)) p4_2 = ∀ (a : NSA.Obj.El I), Sub.contains (V a) (apply (g a)
          (El.eval p4_2 a))); refine Eq.trans (?_ : Sub.contains (preimage (block g) (Sub.pi V)) p4_2 = Sub.contains (Sub.pi V) (apply (block g) p4_2)) (?_ : Sub.contains (Sub.pi V) (apply
          (block g) p4_2) = ∀ (a : NSA.Obj.El I), Sub.contains (V a) (apply (g a) (El.eval p4_2 a))); exact propext mem_preimage; refine Eq.trans (?_ : Sub.contains (Sub.pi V) (apply (block g) p4_2) = ∀ (i : NSA.Obj.El I), Sub.contains
          (V i) (El.eval (apply (block g) p4_2) i)) (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (V a) (El.eval (apply (block g) p4_2) a)) = ∀ (a : NSA.Obj.El I), Sub.contains (V a) (apply (g a) (El.eval p4_2 a))); exact propext (Sub.mem_pi
          (_root_.id fun I => hB I) (_root_.id fun I => hV I)); exact forall_congr fun i => congrArg (Sub.contains (V i)) (eval_block (_root_.id fun I => hA I) (_root_.id fun I => hB I) (_root_.id fun I => hg I)); refine Eq.trans
          (?_ : Sub.contains (Sub.pi fun (i : NSA.Obj.El I) => preimage (g i) (V i)) p4_2 = ∀ (i : NSA.Obj.El I), Sub.contains (preimage (g i) (V i)) (El.eval p4_2 i)) (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (preimage (g a) (V a))
          (El.eval p4_2 a)) = ∀ (a : NSA.Obj.El I), Sub.contains (V a) (apply (g a) (El.eval p4_2 a))); exact propext (Sub.mem_pi (_root_.id fun I => hA I) (_root_.id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app
          (Plot.app (legal_preimage J) (Plot.app (hA J) a :) :) (Plot.app (hB J) a :) :) (Plot.app (hg J) a :) :) (Plot.app (hV J) a :) :))); refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), Sub.contains (preimage (g i) (V i))
          (El.eval p4_2 i) = Sub.contains (V i) (apply (g i) (El.eval p4_2 i))); intro i; exact propext mem_preimage; exact iff_self (∀ (i : NSA.Obj.El I), Sub.contains (V i) (apply (g i) (El.eval p4_2 i))))

theorem image_block_pi {U : ∀ i, (A i).Sub}
    (hA : Legal A) (hB : Legal B)
    (hg : Legal g) (hU : Legal U) :
    (block g).image (Sub.pi U) = Sub.pi fun i => (g i).image (U i) := by
  ext x
  rw [mem_image, Sub.mem_pi (hA := by exact fun I => hB I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hg J) a)) (Plot.app
    (hU J) a))]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    rw [eval_block (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hg := by exact fun I => hg I)]
    exact mem_image_of_mem _ (Sub.eval_mem hy i)
  · intro hx
    obtain ⟨y,hy,k⟩ := lift_image (hX := by exact fun I => hA I) (hY := by exact fun I => hB I) (hf := by exact fun I => hg I) (hU := by exact fun I => hU I)
      (hy := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hB I_1)) (legal_auto x I_1)) g U x.eval hx
    refine ⟨El.pi y, ?_, ?_⟩
    · (rename_i p4_1; refine of_eq_true (?_ : Sub.contains (Sub.pi U) (El.pi y) = True); refine Eq.trans (?_ : Sub.contains (Sub.pi U) (El.pi y) = ∀ (i : NSA.Obj.El I), Sub.contains (U i) (El.eval (El.pi y) i))
         (?_ : (∀ (a : NSA.Obj.El I), Sub.contains (U a) (El.eval (El.pi y) a)) = True); exact propext (Sub.mem_pi (_root_.id fun I => hA I) (_root_.id fun I => hU I)); exact Eq.trans (forall_congr fun i => Eq.trans (congrArg (Sub.contains
         (U i)) (El.eval_pi (_root_.id fun I => hA I) (_root_.id fun I => hy I))) ((fun i => eq_true (k i).1) i)) (implies_true (NSA.Obj.El I)))
    · ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (eval_block (_root_.id fun I => hA I) (_root_.id fun I => hB I) (_root_.id fun I => hg I)) (Eq.trans (congrArg (apply (g p4_2)) (El.eval_pi
      (_root_.id fun I => hA I) (_root_.id fun I => hy I))) ((fun i => (k i).2) p4_2)))) (El.eval x p4_2)) (eq_self (El.eval x p4_2))))

theorem ker_block
    (hA : Legal A) (hB : Legal B) (hg : Legal g) :
    (block g).ker = Sub.pi fun i => (g i).ker := by
  simpa using preimage_block_pi (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hg := by exact fun I => hg I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_bot J) (Plot.app (hB J) a)) (g := g)
    (V := fun _ => ⊥)

theorem range_block
    (hA : Legal A) (hB : Legal B) (hg : Legal g) :
    (block g).range = Sub.pi fun i => (g i).range := by
  exact Eq.mp
          (congrFun' (congrArg Eq (congrArg (image (block g)) (Sub.pi_top (_root_.id fun I => hA I))))
            (Sub.pi fun i => range (g i)))
          (image_block_pi (fun I => hA I) (fun I => hB I) (fun I => hg I) fun I_1 =>
            plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hA J) a))

end

/-- Isomorphism for equal types. -/
def ofEq (h : X = Y) : X ⟶ₕ Y := by subst Y; exact id X

@[simp] theorem ofEq_rfl : ofEq (rfl : X = X) = id X := rfl

theorem legal_ofEq : Legal (@ofEq G kx C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj C), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), x i = x_1 i), Plot x_2 → Plot fun i => ofEq (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun T X hX Y hY h hh => (?_ : Plot fun i => ofEq (h i))
  cases funext h
  simp only [ofEq_rfl]
  exact Plot.app (legal_id T) hY


open Classical in
/-- Single-coordinate injection. -/
def single (A : I → C.Obj) (i : I) : A i ⟶ₕ Πₕ j, A j :=
  pi fun j => if h : i = j then ofEq (congrArg A h) else 0

set_option maxRecDepth 100000 in
theorem legal_single : Legal (@single G kx C) := by unfold single; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q14 := internalSpace Dyn
                                                                             let q15 := C.zoneSpace
                                                                             let q16 := Space.hom q14 (Space.prod (internalSpace Dyn) (Space.prod q15 q15))
                                                                             have q60 := fun {q55 : Obj} (q56 : NSA.Obj.El q55 → HX.Obj C) (q57 : NSA.Obj.El q55) (q58 : NSA.Obj.El q55) (q59 : q57 = q58) => @congrArg _ (HX.Obj C) _ _ q56 q59
                                                                             let q82 := Space.hom q16 (Space.hom q14 q15)
                                                                             exact fun (q1 : Probe) => have q84 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                               have q81 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : NSA.Obj.El q6.obj), Scale.Small G (q4 (ieval q7 j))) (q9 : Plot q8) =>
                                                                               have q79 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : (j : NSA.Obj.El q10.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 j))) → HX.Obj C)
                                                                               (q13 : Plot q12) => have q77 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q10.obj)) (q19 : (j : NSA.Obj.El q17.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11
                                                                               (ieval q18 j))))) (q20 : Plot q19) => have q21 := (Plot.app (@legal_ieval_const q17.obj q10.obj q18 q17) (plot_id q17) :); have q22 := (Plot.app
                                                                               (@legal_ieval_const q10.obj q6.obj q11 q17) q21 :); have q23 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q17) q22 :); have q24 := (Plot.app
                                                                               (@legal_pi G kx C q17) (Plot.app (Plot.asLegal q5 q17) q23) :); have q26 := (fun (q25 : NSA.Obj.El q17.obj) => q8 (ieval q11 (ieval q18 q25)) :);
                                                                               have q27 := (@Plot.app _ _ _ _ _ _ _ _ q24 q26 (@plot_proof q17 _ q26) :); have q28 := (Plot.app (Plot.app (Plot.asLegal q13 q17) q21) q20 :);
                                                                               have q29 := (Plot.app (Plot.app q27 q28) (Plot.app (Plot.asLegal q13 q17) q21) :); have q75 := (fun (q30 : Probe) (q31 : NSA.Obj.El (Arr q30.obj q17.obj))
                                                                               (q32 : (j : NSA.Obj.El q30.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q18 (ieval q31 j)))))) (q33 : Plot q32) => have q34 := (Plot.app
                                                                               (@legal_ieval_const q30.obj q17.obj q31 q30) (plot_id q30) :); have q35 := (Plot.app (@legal_ieval_const q17.obj q10.obj q18 q30) q34 :); have q36 := (Plot.app
                                                                               (@legal_ieval_const q10.obj q6.obj q11 q30) q35 :); have q37 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q30) q36 :); have q38 := (Plot.app
                                                                               (legal_internal_eq q30) (Plot.app (Plot.asLegal q5 q30) q37) :); have q39 := (Plot.app q38 (Plot.app (Plot.asLegal q20 q30) q34) :); have q54 := (fun
                                                                               (q40 : Probe) (q41 : NSA.Obj.El (Arr q40.obj q30.obj)) (q42 : ∀ (j : NSA.Obj.El q40.obj), q19 (ieval q31 (ieval q41 j)) = q32 (ieval q41 j)) (q43 : Plot q42) =>
                                                                               have q44 := (Plot.app (@legal_ieval_const q40.obj q30.obj q41 q40) (plot_id q40) :); have q45 := (Plot.app (@legal_ieval_const q30.obj q17.obj q31 q40) q44 :);
                                                                               have q46 := (Plot.app (@legal_ieval_const q17.obj q10.obj q18 q40) q45 :); have q47 := (Plot.app (Plot.app (Plot.asLegal q13 q40) q46) (Plot.app
                                                                               (Plot.asLegal q20 q40) q45) :); have q48 := (Plot.app (Plot.app (Plot.asLegal q13 q40) q46) (Plot.app (Plot.asLegal q33 q40) q44) :); have q49 := (Plot.app
                                                                               (Plot.app (@legal_ofEq G kx C q40) q47) q48 :); have q52 := (fun (q50 : NSA.Obj.El q40.obj) => @congrArg _ (HX.Obj C) _ _ (q12 (ieval q18 (ieval q31
                                                                               (ieval q41 q50)))) (q42 q50) :); (@Plot.app _ _ _ _ _ _ _ _ q49 q52 (@plot_proof q40 _ q52) :) :); have q61 := (@plot_fun q30 (fun i => q19
                                                                               (ieval q31 i) = q32 i) (fun i x => Hom (q12 (ieval q18 (ieval q31 i)) (q19 (ieval q31 i))) (q12 (ieval q18 (ieval q31 i)) (q32 i))) (trivialSpace Unit) q15
                                                                               (fun i => instLawTrivialSpaceUnit (q19 (ieval q31 i) = q32 i)) (fun i x => instLawZoneSpace) (fun i h => ofEq (q60 (q12 (ieval q18 (ieval q31 i))) (q19
                                                                               (ieval q31 i)) (q32 i) h)) q54 :); have q72 := (fun (q62 : Probe) (q63 : NSA.Obj.El (Arr q62.obj q30.obj)) (q64 : ∀ (j : NSA.Obj.El q62.obj), ¬q19 (ieval q31
                                                                               (ieval q63 j)) = q32 (ieval q63 j)) (q65 : Plot q64) => have q66 := (Plot.app (@legal_ieval_const q62.obj q30.obj q63 q62) (plot_id q62) :);
                                                                               have q67 := (Plot.app (@legal_ieval_const q30.obj q17.obj q31 q62) q66 :); have q68 := (Plot.app (@legal_ieval_const q17.obj q10.obj q18 q62) q67 :);
                                                                               have q69 := (Plot.app (Plot.app (Plot.asLegal q13 q62) q68) (Plot.app (Plot.asLegal q20 q62) q67) :); have q70 := (Plot.app (Plot.app (Plot.asLegal q13 q62) q68)
                                                                               (Plot.app (Plot.asLegal q33 q62) q66) :); (Plot.app (Plot.app (@legal_zero G kx C q62) q69) q70 :) :); have q73 := (@plot_fun q30 (fun i => ¬q19
                                                                               (ieval q31 i) = q32 i) (fun i x => Hom (q12 (ieval q18 (ieval q31 i)) (q19 (ieval q31 i))) (q12 (ieval q18 (ieval q31 i)) (q32 i))) (trivialSpace Unit) q15
                                                                               (fun i => instLawTrivialSpaceUnit ¬q19 (ieval q31 i) = q32 i) (fun i x => instLawZoneSpace) (fun i h => 0) q72 :); (@plot_dite _ _ _ _ _ (fun i =>
                                                                               Classical.propDecidable (q19 (ieval q31 i) = q32 i)) _ _ (Plot.app q39 q33) q61 q73 :) :); have q76 := (@plot_fun q17 (fun i => NSA.Obj.El (q4 (ieval q7
                                                                               (ieval q11 (ieval q18 i))))) (fun i x => Hom (q12 (ieval q18 i) (q19 i)) (q12 (ieval q18 i) x)) q14 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                                                                               (ieval q11 (ieval q18 i))))) (fun i x => instLawZoneSpace) (fun (i : NSA.Obj.El q17.obj) => fun (j : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q18 i))))) =>
                                                                               @dite (Hom (q12 (ieval q18 i) (q19 i)) (q12 (ieval q18 i) j)) (q19 i = j) (Classical.propDecidable (q19 i = j)) (fun h => ofEq (q60 (q12 (ieval q18 i))
                                                                               (q19 i) j h)) (fun h => 0)) q75 :); (Plot.app q29 q76 :) :); (@plot_fun q10 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) (fun i x => Hom (q12 i x) (Obj.pi
                                                                               fun i_1 => q12 i i_1)) q14 q15 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 i)))) (fun i x => instLawZoneSpace) (fun (i : NSA.Obj.El q10.obj) =>
                                                                               fun (x23 : NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) => @pi G kx C (q4 (ieval q7 (ieval q11 i))) _ (q12 i x23) (q12 i) (fun (j : NSA.Obj.El (q4 (ieval q7
                                                                               (ieval q11 i)))) => @dite (Hom (q12 i x23) (q12 i j)) (x23 = j) (Classical.propDecidable (x23 = j)) (fun h => ofEq (q60 (q12 i) x23 j h)) (fun h =>
                                                                               0))) q77 :) :); (@plot_fun q6 (fun i => NSA.Obj.El (q4 (ieval q7 i)) → HX.Obj C) (fun i x => (i_1 : NSA.Obj.El (q4 (ieval q7 i))) → Hom (x i_1) (Obj.pi fun i =>
                                                                               x i)) q16 (Space.hom q14 q15) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q6.obj) => fun (A : NSA.Obj.El (q4
                                                                               (ieval q7 i)) → HX.Obj C) => fun (x20 : NSA.Obj.El (q4 (ieval q7 i))) => @pi G kx C (q4 (ieval q7 i)) _ (A x20) A (fun (j : NSA.Obj.El (q4 (ieval q7 i))) =>
                                                                               @dite (Hom (A x20) (A j)) (x20 = j) (Classical.propDecidable (x20 = j)) (fun h => ofEq (q60 A x20 j h)) (fun h => 0))) q79 :) :); (@plot_fun q2 (fun i =>
                                                                               Scale.Small G (q4 i)) (fun i x => (A : NSA.Obj.El (q4 i) → HX.Obj C) → (i_1 : NSA.Obj.El (q4 i)) → Hom (A i_1) (Obj.pi fun i => A i)) (trivialSpace Unit) q82
                                                                               (fun i => instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun [x16 : Scale.Small G (q4 i)] => fun
                                                                               (A : NSA.Obj.El (q4 i) → HX.Obj C) => fun (x18 : NSA.Obj.El (q4 i)) => @pi G kx C (q4 i) _ (A x18) A (fun (j : NSA.Obj.El (q4 i)) => @dite (Hom (A x18) (A j))
                                                                               (x18 = j) (Classical.propDecidable (x18 = j)) (fun h => ofEq (q60 A x18 j h)) (fun h => 0))) q81 :) :);
                                                                               (@plot_fun q1 (fun i => Obj) (fun i x => [inst : Scale.Small G x] → (A : NSA.Obj.El x → HX.Obj C) → (i : NSA.Obj.El x) → Hom (A i) (Obj.pi fun i => A i))
                                                                                  (internalSpace Dyn) (Space.hom (trivialSpace Unit) q82) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun
                                                                                  (i : NSA.Obj.El q1.obj) => fun {I : Obj} => fun [x13 : Scale.Small G I] => fun (A : NSA.Obj.El I → HX.Obj C) => fun (x15 : NSA.Obj.El I) => @pi G kx C I _
                                                                                  (A x15) A (fun (j : NSA.Obj.El I) => @dite (Hom (A x15) (A j)) (x15 = j) (Classical.propDecidable (x15 = j)) (fun h => ofEq (q60 A x15 j h)) (fun h =>
                                                                                  0))) q84 :))

variable {i j : I} {x : (A i).El s}

@[simp] theorem eval_single_self (hA : Legal A) :
    (single A i x).eval i = x := by
  rw [single, eval_pi (hA := by exact fun I => hA I) (hf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i_1 x => Hom (A i) (A x)) fun J r x a => @plot_dite _ (fun i_1 => Hom (A i) (A (x i_1))) _ _ (fun i_1 =>
                                                                 i = x i_1) (fun i_1 => Classical.propDecidable (i = x i_1)) _ _ (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Prop) (f := fun i_1 y => i = y) (Plot.app
                                                                 (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El I → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El x → NSA.Obj.El x → Prop)
                                                                 (f := fun x A x_1 y => x_1 = y) (legal_internal_eq J) (legal_auto I J)) (legal_auto i J)) a) (plot_fun (α := fun i_1 => i = x i_1) (β := fun i_1 x_1 => Hom (A i) (A (x i_1)))
                                                                 fun J_1 r x_1 a_1 => Plot.app (α := fun i_1 => A i = A (x (ieval r i_1))) (β := fun i_1 x_2 => Hom (A i) (A (x (ieval r i_1)))) (Plot.app (α := fun i => HX.Obj C)
                                                                 (β := fun i_1 x => A i = x → Hom (A i) x) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => {Y : HX.Obj C} → x = Y → Hom x Y) (legal_ofEq J_1) (legal_auto (A i) J_1))
                                                                 (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (hA J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El I) (Plot.asLegal (α := fun i =>
                                                                 NSA.Obj.El I) a J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i_1 =>
                                                                 (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj.{0}} (A : NSA.Obj.El I → HX.Obj C) (i j : NSA.Obj.El I) (h : i = j) => congrArg A h) A i (x (ieval r i_1)) (x_1 i_1))
                                                                 (plot_proof (p := fun i_1 => A i = A (x (ieval r i_1))) fun i_1 => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj.{0}} (A : NSA.Obj.El I → HX.Obj C) (i j : NSA.Obj.El I)
                                                                 (h : i = j) => congrArg A h) A i (x (ieval r i_1)) (x_1 i_1))) (plot_fun (α := fun i_1 => ¬i = x i_1) (β := fun i_1 x_1 => Hom (A i) (A (x i_1))) fun J_1 r x_1 a_1 => Plot.app
    (α := fun i => HX.Obj C) (β := fun i_1 => Hom (A i)) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (Y : HX.Obj C) → Hom x Y) (legal_zero J_1) (legal_auto (A i) J_1)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x =>
    HX.Obj C) (hA J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El I) (Plot.asLegal (α := fun i => NSA.Obj.El I) a J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J)
    (legal_ieval_const r J_1) (plot_id J_1)))))), dif_pos rfl]; simp

@[simp] theorem eval_single_of_ne (h : j ≠ i) (hA : Legal A) :
    (single A i x).eval j = 0 := by
  rw [single, eval_pi (hA := by exact fun I => hA I) (hf := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i_1 x => Hom (A i) (A x)) fun J r x a => @plot_dite _ (fun i_1 => Hom (A i) (A (x i_1))) _ _ (fun i_1 =>
                                                                 i = x i_1) (fun i_1 => Classical.propDecidable (i = x i_1)) _ _ (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Prop) (f := fun i_1 y => i = y) (Plot.app
                                                                 (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El I → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El x → NSA.Obj.El x → Prop)
                                                                 (f := fun x A x_1 y => x_1 = y) (legal_internal_eq J) (legal_auto I J)) (legal_auto i J)) a) (plot_fun (α := fun i_1 => i = x i_1) (β := fun i_1 x_1 => Hom (A i) (A (x i_1)))
                                                                 fun J_1 r x_1 a_1 => Plot.app (α := fun i_1 => A i = A (x (ieval r i_1))) (β := fun i_1 x_2 => Hom (A i) (A (x (ieval r i_1)))) (Plot.app (α := fun i => HX.Obj C)
                                                                 (β := fun i_1 x => A i = x → Hom (A i) x) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => {Y : HX.Obj C} → x = Y → Hom x Y) (legal_ofEq J_1) (legal_auto (A i) J_1))
                                                                 (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (hA J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El I) (Plot.asLegal (α := fun i =>
                                                                 NSA.Obj.El I) a J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i_1 =>
                                                                 (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj.{0}} (A : NSA.Obj.El I → HX.Obj C) (i j : NSA.Obj.El I) (h : i = j) => congrArg A h) A i (x (ieval r i_1)) (x_1 i_1))
                                                                 (plot_proof (p := fun i_1 => A i = A (x (ieval r i_1))) fun i_1 => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj.{0}} (A : NSA.Obj.El I → HX.Obj C) (i j : NSA.Obj.El I)
                                                                 (h : i = j) => congrArg A h) A i (x (ieval r i_1)) (x_1 i_1))) (plot_fun (α := fun i_1 => ¬i = x i_1) (β := fun i_1 x_1 => Hom (A i) (A (x i_1))) fun J_1 r x_1 a_1 => Plot.app
    (α := fun i => HX.Obj C) (β := fun i_1 => Hom (A i)) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (Y : HX.Obj C) → Hom x Y) (legal_zero J_1) (legal_auto (A i) J_1)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x =>
    HX.Obj C) (hA J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El I) (Plot.asLegal (α := fun i => NSA.Obj.El I) a J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J)
    (legal_ieval_const r J_1) (plot_id J_1)))))), dif_neg (Ne.symm h)]; simp

theorem eval_single [DecidableEq I] {x : X.El s} :
    (single (fun _ => X) i x).eval j = if j = i then x else 0 := by
  split
  · subst j; rw [eval_single_self (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]
  · exact eval_single_of_ne (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) ‹_›


variable {U : ∀ i, (A i).Sub}

theorem preimage_single_pi (hA : Legal A) (hU : Legal U) :
    (single A i).preimage (Sub.pi U) = U i := by
  ext x
  rw [mem_preimage, Sub.mem_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I)]
  constructor
  · intro h; exact Eq.mp (congrArg (Sub.contains (U i)) (eval_single_self (_root_.id fun I => hA I))) (h i)
  · intro hx j
    by_cases h : j = i
    · subst j; rwa [eval_single_self (hA := by exact fun I => hA I)]
    · rw [eval_single_of_ne (hA := by exact fun I => hA I) h]; simp

@[simp] theorem single_mem_pi (hA : Legal A) (hU : Legal U) :
    single A i x ∈ₕ Sub.pi U ↔ x ∈ₕ U i := by
  rw [← mem_preimage, preimage_single_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I)]

theorem image_eval_pi (hA : Legal A) (hU : Legal U) :
    (eval A i).image (Sub.pi U) = U i := by
  ext x; rw [mem_image]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact Sub.eval_mem hy _, fun hx =>
    ⟨single A i x, (single_mem_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) ..).mpr hx, eval_single_self (hA := by exact fun I => hA I) ..⟩⟩

end Hom
end OAI.NumberTheory.RankCircuits.HX
