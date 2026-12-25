-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Fringe

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

lemma rank_left (f : Y ⟶ₕ Z) (g : X ⟶ₕ Y) :
    (f.comp g).rank ≤ f.rank := by
  unfold Hom.rank Hom.range
  rw [Hom.image_comp]
  exact Sub.dim_mono (f.image_mono le_top)

lemma rank_right (f : Y ⟶ₕ Z) (g : X ⟶ₕ Y) :
    (f.comp g).rank ≤ g.rank := by
  unfold Hom.rank Hom.range
  rw [Hom.image_comp]
  exact f.dim_image_le _

lemma rank_entry (f : X.pow J ⟶ₕ Y.pow I) (i j) :
    (f.entry i j).rank ≤ f.rank :=
  (rank_right _ _).trans (rank_left ..)

lemma recover_two {W : C.Obj} (A : X ⟶ₕ Y) (B : Z ⟶ₕ W)
    (pre : Bool → (X ⟶ₕ Z)) (post : Bool → (W ⟶ₕ Y))
    (recover : ∀ a b, (post a).comp (B.comp (pre b)) = if a = b then A else 0) :
    A.rank + A.rank ≤ B.rank := by
  let read := (post false).pair (post true)
  have h : A.range.prod A.range ≤ (read.comp B).range := by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx⟩ := Hom.mem_range.mp (Sub.mem_prod.mp hy).1
    obtain ⟨t,ht⟩ := Hom.mem_range.mp (Sub.mem_prod.mp hy).2

    have eqn a b (x : X.El ⊤) :
        post a (B (pre b x)) = (if a = b then A else (0 : X ⟶ₕ Y)) x := by
      rw [← recover]; simp
    exact Hom.mem_range.mpr
      ⟨pre false x + pre true t, by ext <;> simp [read,eqn,hx,ht]⟩
  refine le_trans ?_ (rank_right read B)
  unfold Hom.rank
  rw [← Sub.dim_prod]
  exact Sub.dim_mono h

/-- Composite through 2-by-2 array. -/
def twin (f : Bool → Bool → (X ⟶ₕ Y))
    (inlet : Bool → (X ⟶ₕ X)) (outlet : Bool → (Y ⟶ₕ Y)) : X ⟶ₕ Y :=
  let g r := (outlet r).comp
    ((f r false).comp (inlet false) + (f r true).comp (inlet true))
  g false + g true

open Hom (single eval)

set_option maxRecDepth 100000 in
/-- Block recovery gives rank bound. -/
lemma double_bit {H K : NSA.Obj.{0}} [G.Small H] [G.Small K]
    (A : X.pow J ⟶ₕ Y.pow I) (B : X.pow K ⟶ₕ Y.pow H)
    (r : Bool → I → H) (c : Bool → J → K)
    (inlet : Bool → Bool → (X ⟶ₕ X)) (outlet : Bool → Bool → (Y ⟶ₕ Y))
    (recovery : ∀ a b i j,
      twin (fun s t => B.entry (r s i) (c t j)) (inlet b) (outlet a) =
      if a = b then A.entry i j else 0)
    (lr : ∀ b, Legal (r b)) (lc : ∀ b, Legal (c b)) :
    A.rank + A.rank ≤ B.rank := by

  let pre b : X.pow J ⟶ₕ X.pow K :=
    Hom.copi fun j =>
      (single (fun _ => X) (c false j)).comp (inlet b false) +
      (single (fun _ => X) (c true j)).comp (inlet b true)
  let post a : Y.pow H ⟶ₕ Y.pow I :=
    Hom.pi fun i =>
      (outlet a false).comp (eval (fun _ => Y) (r false i)) +
      (outlet a true).comp (eval (fun _ => Y) (r true i))
  refine recover_two A B pre post ?_
  intro a b
  refine Hom.entry_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) (fun i j => ?_)
  have rc₀ := lr false
  have rc₁ := lr true
  have cc₀ := lc false
  have cc₁ := lc true
  ext x
  rw [show (if a = b then A else 0).entry i j = (if a = b then A.entry i j else 0) by split <;> simp]
  rw [← recovery]
  refine Eq.mpr
           (id
             (congr
               (congrArg Eq
                 (Eq.trans
                   (Hom.entry_apply
                     (Hom.comp
                       (Hom.pi fun i =>
                         Hom.comp (outlet a false) (eval (fun x => Y) (r false i)) +
                           Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                       (Hom.comp B
                         (Hom.copi fun j =>
                           Hom.comp (single (fun x => X) (c false j)) (inlet b false) +
                             Hom.comp (single (fun x => X) (c true j)) (inlet b true))))
                     i j x)
                   (Eq.trans
                     (Eq.trans
                       (congrFun'
                         (congrArg El.eval
                           (Eq.trans
                             (Hom.comp_apply
                               (Hom.pi fun i =>
                                 Hom.comp (outlet a false) (eval (fun x => Y) (r false i)) +
                                   Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                               (Hom.comp B
                                 (Hom.copi fun j =>
                                   Hom.comp (single (fun x => X) (c false j)) (inlet b false) +
                                     Hom.comp (single (fun x => X) (c true j)) (inlet b true)))
                               (Hom.apply (single (fun x => X) j) x))
                             (Eq.trans
                               (congrArg
                                 (Hom.apply
                                   (Hom.pi fun i =>
                                     Hom.comp (outlet a false) (eval (fun x => Y) (r false i)) +
                                       Hom.comp (outlet a true) (eval (fun x => Y) (r true i))))
                                 (Eq.trans
                                   (Hom.comp_apply B
                                     (Hom.copi fun j =>
                                       Hom.comp (single (fun x => X) (c false j)) (inlet b false) +
                                         Hom.comp (single (fun x => X) (c true j)) (inlet b true))
                                     (Hom.apply (single (fun x => X) j) x))
                                   (Eq.trans
                                     (congrArg (Hom.apply B)
                                       (Eq.trans
                                         (Hom.copi_single
                                           (id fun I => plot_fun fun J_1 r x a => legal_auto X J_1)
                                           (id fun I =>
                                             plot_fun fun J_1 r x a =>
                                               Plot.app
                                                 (Plot.app
                                                   (Plot.app
                                                     (Plot.app (Hom.legal_add J_1) (legal_auto X J_1))
                                                     (legal_auto (pi fun j => X) J_1))
                                                   (Plot.app
                                                     (Plot.app
                                                       (Plot.app
                                                         (Plot.app
                                                           (Plot.app (Hom.legal_comp J_1) (legal_auto X J_1))
                                                           (legal_auto X J_1))
                                                         (legal_auto (pi fun j => X) J_1))
                                                       (Plot.app
                                                         (Plot.app
                                                           (Plot.app
                                                             (Plot.app (Hom.legal_single J_1)
                                                               (legal_auto K J_1))
                                                             (plot_proof fun i => ‹Scale.Small G K›))
                                                           (plot_fun fun J r x a => legal_auto X J))
                                                         (Plot.app (cc₀ J_1) a)))
                                                     (legal_auto (inlet b false) J_1)))
                                                 (Plot.app
                                                   (Plot.app
                                                     (Plot.app
                                                       (Plot.app
                                                         (Plot.app (Hom.legal_comp J_1) (legal_auto X J_1))
                                                         (legal_auto X J_1))
                                                       (legal_auto (pi fun j => X) J_1))
                                                     (Plot.app
                                                       (Plot.app
                                                         (Plot.app
                                                           (Plot.app (Hom.legal_single J_1)
                                                             (legal_auto K J_1))
                                                           (plot_proof fun i => ‹Scale.Small G K›))
                                                         (plot_fun fun J r x a => legal_auto X J))
                                                       (Plot.app (cc₁ J_1) a)))
                                                   (legal_auto (inlet b true) J_1))))
                                         (Eq.trans
                                           (Hom.add_apply
                                             (Hom.comp (single (fun x => X) (c false j)) (inlet b false))
                                             (Hom.comp (single (fun x => X) (c true j)) (inlet b true)) x)
                                           (congr
                                             (congrArg HAdd.hAdd
                                               (Hom.comp_apply (single (fun x => X) (c false j))
                                                 (inlet b false) x))
                                             (Hom.comp_apply (single (fun x => X) (c true j)) (inlet b true)
                                               x)))))
                                     (Hom.apply_add B
                                       (Hom.apply (single (fun x => X) (c false j))
                                         (Hom.apply (inlet b false) x))
                                       (Hom.apply (single (fun x => X) (c true j))
                                         (Hom.apply (inlet b true) x))))))
                               (Hom.apply_add
                                 (Hom.pi fun i =>
                                   Hom.comp (outlet a false) (eval (fun x => Y) (r false i)) +
                                     Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                                 (Hom.apply B
                                   (Hom.apply (single (fun x => X) (c false j))
                                     (Hom.apply (inlet b false) x)))
                                 (Hom.apply B
                                   (Hom.apply (single (fun x => X) (c true j))
                                     (Hom.apply (inlet b true) x)))))))
                         i)
                       (El.eval_add
                         (Hom.apply
                           (Hom.pi fun i =>
                             Hom.comp (outlet a false) (eval (fun x => Y) (r false i)) +
                               Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                           (Hom.apply B
                             (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x))))
                         (Hom.apply
                           (Hom.pi fun i =>
                             Hom.comp (outlet a false) (eval (fun x => Y) (r false i)) +
                               Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                           (Hom.apply B
                             (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x))))
                         i))
                     (congr
                       (congrArg HAdd.hAdd
                         (Eq.trans
                           (Hom.eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto Y J)
                             (id fun I_1 =>
                               plot_fun fun J r_1 x a_1 =>
                                 Plot.app
                                   (Plot.app
                                     (Plot.app (Plot.app (Hom.legal_add J) (legal_auto (pi fun i => Y) J))
                                       (legal_auto Y J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app
                                             (Plot.app (Hom.legal_comp J) (legal_auto (pi fun i => Y) J))
                                             (legal_auto Y J))
                                           (legal_auto Y J))
                                         (legal_auto (outlet a false) J))
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto H J))
                                             (plot_proof fun i => ‹Scale.Small G H›))
                                           (plot_fun fun J_1 r x a => legal_auto Y J_1))
                                         (Plot.app (rc₀ J) a_1))))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Hom.legal_comp J) (legal_auto (pi fun i => Y) J))
                                           (legal_auto Y J))
                                         (legal_auto Y J))
                                       (legal_auto (outlet a true) J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto H J))
                                           (plot_proof fun i => ‹Scale.Small G H›))
                                         (plot_fun fun J_1 r x a => legal_auto Y J_1))
                                       (Plot.app (rc₁ J) a_1)))))
                           (Eq.trans
                             (Hom.add_apply (Hom.comp (outlet a false) (eval (fun x => Y) (r false i)))
                               (Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                               (Hom.apply B
                                 (Hom.apply (single (fun x => X) (c false j))
                                   (Hom.apply (inlet b false) x))))
                             (congr
                               (congrArg HAdd.hAdd
                                 (Hom.comp_apply (outlet a false) (eval (fun x => Y) (r false i))
                                   (Hom.apply B
                                     (Hom.apply (single (fun x => X) (c false j))
                                       (Hom.apply (inlet b false) x)))))
                               (Hom.comp_apply (outlet a true) (eval (fun x => Y) (r true i))
                                 (Hom.apply B
                                   (Hom.apply (single (fun x => X) (c false j))
                                     (Hom.apply (inlet b false) x))))))))
                       (Eq.trans
                         (Hom.eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto Y J)
                           (id fun I_1 =>
                             plot_fun fun J r_1 x a_1 =>
                               Plot.app
                                 (Plot.app
                                   (Plot.app (Plot.app (Hom.legal_add J) (legal_auto (pi fun i => Y) J))
                                     (legal_auto Y J))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app
                                           (Plot.app (Hom.legal_comp J) (legal_auto (pi fun i => Y) J))
                                           (legal_auto Y J))
                                         (legal_auto Y J))
                                       (legal_auto (outlet a false) J))
                                     (Plot.app
                                       (Plot.app
                                         (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto H J))
                                           (plot_proof fun i => ‹Scale.Small G H›))
                                         (plot_fun fun J_1 r x a => legal_auto Y J_1))
                                       (Plot.app (rc₀ J) a_1))))
                                 (Plot.app
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (pi fun i => Y) J))
                                         (legal_auto Y J))
                                       (legal_auto Y J))
                                     (legal_auto (outlet a true) J))
                                   (Plot.app
                                     (Plot.app
                                       (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto H J))
                                         (plot_proof fun i => ‹Scale.Small G H›))
                                       (plot_fun fun J_1 r x a => legal_auto Y J_1))
                                     (Plot.app (rc₁ J) a_1)))))
                         (Eq.trans
                           (Hom.add_apply (Hom.comp (outlet a false) (eval (fun x => Y) (r false i)))
                             (Hom.comp (outlet a true) (eval (fun x => Y) (r true i)))
                             (Hom.apply B
                               (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x))))
                           (congr
                             (congrArg HAdd.hAdd
                               (Hom.comp_apply (outlet a false) (eval (fun x => Y) (r false i))
                                 (Hom.apply B
                                   (Hom.apply (single (fun x => X) (c true j))
                                     (Hom.apply (inlet b true) x)))))
                             (Hom.comp_apply (outlet a true) (eval (fun x => Y) (r true i))
                               (Hom.apply B
                                 (Hom.apply (single (fun x => X) (c true j))
                                   (Hom.apply (inlet b true) x)))))))))))
               (Eq.trans
                 (Hom.add_apply
                   (Hom.comp (outlet a false)
                     (Hom.comp (Hom.entry B (r false i) (c false j)) (inlet b false) +
                       Hom.comp (Hom.entry B (r false i) (c true j)) (inlet b true)))
                   (Hom.comp (outlet a true)
                     (Hom.comp (Hom.entry B (r true i) (c false j)) (inlet b false) +
                       Hom.comp (Hom.entry B (r true i) (c true j)) (inlet b true)))
                   x)
                 (congr
                   (congrArg HAdd.hAdd
                     (Eq.trans
                       (Hom.comp_apply (outlet a false)
                         (Hom.comp (Hom.entry B (r false i) (c false j)) (inlet b false) +
                           Hom.comp (Hom.entry B (r false i) (c true j)) (inlet b true))
                         x)
                       (Eq.trans
                         (congrArg (Hom.apply (outlet a false))
                           (Eq.trans
                             (Hom.add_apply (Hom.comp (Hom.entry B (r false i) (c false j)) (inlet b false))
                               (Hom.comp (Hom.entry B (r false i) (c true j)) (inlet b true)) x)
                             (congr
                               (congrArg HAdd.hAdd
                                 (Eq.trans
                                   (Hom.comp_apply (Hom.entry B (r false i) (c false j)) (inlet b false) x)
                                   (Hom.entry_apply B (r false i) (c false j)
                                     (Hom.apply (inlet b false) x))))
                               (Eq.trans
                                 (Hom.comp_apply (Hom.entry B (r false i) (c true j)) (inlet b true) x)
                                 (Hom.entry_apply B (r false i) (c true j) (Hom.apply (inlet b true) x))))))
                         (Hom.apply_add (outlet a false)
                           (El.eval
                             (Hom.apply B
                               (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x)))
                             (r false i))
                           (El.eval
                             (Hom.apply B
                               (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x)))
                             (r false i))))))
                   (Eq.trans
                     (Hom.comp_apply (outlet a true)
                       (Hom.comp (Hom.entry B (r true i) (c false j)) (inlet b false) +
                         Hom.comp (Hom.entry B (r true i) (c true j)) (inlet b true))
                       x)
                     (Eq.trans
                       (congrArg (Hom.apply (outlet a true))
                         (Eq.trans
                           (Hom.add_apply (Hom.comp (Hom.entry B (r true i) (c false j)) (inlet b false))
                             (Hom.comp (Hom.entry B (r true i) (c true j)) (inlet b true)) x)
                           (congr
                             (congrArg HAdd.hAdd
                               (Eq.trans
                                 (Hom.comp_apply (Hom.entry B (r true i) (c false j)) (inlet b false) x)
                                 (Hom.entry_apply B (r true i) (c false j) (Hom.apply (inlet b false) x))))
                             (Eq.trans (Hom.comp_apply (Hom.entry B (r true i) (c true j)) (inlet b true) x)
                               (Hom.entry_apply B (r true i) (c true j) (Hom.apply (inlet b true) x))))))
                       (Hom.apply_add (outlet a true)
                         (El.eval
                           (Hom.apply B
                             (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x)))
                           (r true i))
                         (El.eval
                           (Hom.apply B
                             (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x)))
                           (r true i)))))))))
           (?_ :
             Hom.apply (outlet a false)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x)))
                       (r false i)) +
                   Hom.apply (outlet a true)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x)))
                       (r true i)) +
                 (Hom.apply (outlet a false)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x)))
                       (r false i)) +
                   Hom.apply (outlet a true)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x)))
                       (r true i))) =
               Hom.apply (outlet a false)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x)))
                       (r false i)) +
                   Hom.apply (outlet a false)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x)))
                       (r false i)) +
                 (Hom.apply (outlet a true)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c false j)) (Hom.apply (inlet b false) x)))
                       (r true i)) +
                   Hom.apply (outlet a true)
                     (El.eval
                       (Hom.apply B
                         (Hom.apply (single (fun x => X) (c true j)) (Hom.apply (inlet b true) x)))
                       (r true i))))
  exact add_add_add_comm ..

end Dense
end OAI.NumberTheory.RankCircuits.HX
