-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Strum
public import OAI.NumberTheory.EllipticRank.SAM.Twist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Hom Keys
variable {X Z : C.Obj} {I D : NSA.Obj.{0}} {c : Clock G}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

namespace Beat

variable {u : Beat c X} {v : Beat c Z} {f : X ⟶ₕ Z}

theorem stable_top (u : Beat c X) : u.Stable ⊤ := fun _ => le_top

theorem Stable.inf {U W} (a : u.Stable U) (b : u.Stable W) : u.Stable (U ⊓ W) :=
  fun t => le_inf ((image_mono _ inf_le_left).trans (a t))
    ((image_mono _ inf_le_right).trans (b t))

theorem Stable.preimage {W} (b : v.Stable W) (l : u.Locks v f) :
    u.Stable (f.preimage W) := by
  intro t
  rw [←image_le,←image_comp,l,image_comp]
  exact (image_mono _ (image_le.mpr le_rfl)).trans (b t)

theorem Locks.ker (l : u.Locks v f) : u.Stable f.ker :=
  Stable.preimage (W:=⊥) (fun _ => by simp) l

theorem Locks.comp {b : Beat c V} {g : Z ⟶ₕ V} (j : v.Locks b g) (l : u.Locks v f) :
    u.Locks b (g.comp f) := by
  intro; rw [Hom.comp_assoc,l,←Hom.comp_assoc,j,Hom.comp_assoc]

variable (u)

/-- Diagonal beat on a stage. -/
def pack (k : ℕˢ) [G.Small (HFin k)] : Beat c (Stage X k) where
  w a := block fun _ => u.w a
  legal_w := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_block J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (plot_fun fun J_1 r x a => legal_auto X J_1))
                  (plot_fun fun J_1 r x a => legal_auto X J_1)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (u.legal_w J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

  zero := by ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (congrFun' (congrFun (congrArg apply (congrArg block (funext fun x =>
    u.zero))) ⊤) p4_4)) p4_5) (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto (Hom.id X) J)))
    (id_apply (El.eval p4_4 p4_5)))) (congrFun' (congrArg El.eval (id_apply p4_4)) p4_5)) (eq_self (El.eval p4_4 p4_5))))
  add _ _ := by ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (congrFun' (congrFun (congrArg apply (congrArg block (funext fun x =>
    (fun a b => u.add a b) p4_4 p4_5))) ⊤) p4_6)) p4_7) (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a =>
    legal_auto (comp (u.w p4_4) (u.w p4_5)) J))) (comp_apply (u.w p4_4) (u.w p4_5) (El.eval p4_6 p4_7)))) (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (comp_apply (block fun x => u.w p4_4) (block fun x => u.w p4_5) p4_6)) p4_7)
    (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto (u.w p4_4) J))) (congrArg (apply (u.w p4_4))
    (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto (u.w p4_5) J))))) (eq_self (apply (u.w p4_4)
    (apply (u.w p4_5) (El.eval p4_6 p4_7))))))
  period _ := by ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (congrFun' (congrFun (congrArg apply (congrArg block (funext fun x =>
    (fun t => u.period t) p4_4))) ⊤) p4_5)) p4_6) (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto
    (Hom.id X) J))) (id_apply (El.eval p4_5 p4_6)))) (congrFun' (congrArg El.eval (id_apply p4_5)) p4_6)) (eq_self (El.eval p4_5 p4_6))))
  half := by ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (congrFun' (congrFun (congrArg apply (congrArg block (funext fun x =>
    u.half))) ⊤) p4_4)) p4_5) (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto (-Hom.id X) J)))
    (Eq.trans (Hom.neg_apply (Hom.id X) (El.eval p4_4 p4_5)) (congrArg Neg.neg (id_apply (El.eval p4_4 p4_5)))))) (Eq.trans (congrFun' (congrArg El.eval (Eq.trans (Hom.neg_apply (Hom.id (Stage X k)) p4_4) (congrArg Neg.neg
    (id_apply p4_4)))) p4_5) (El.eval_neg p4_4 p4_5))) (eq_self (-El.eval p4_4 p4_5))))
  two_ker := by
    rw [show Hom.id (Stage X k) + Hom.id _ = block (fun _ => Hom.id X + Hom.id X) by
      ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (congrFun' (congrArg El.eval (Eq.trans (Hom.add_apply (Hom.id (Stage X k)) (Hom.id (Stage X k)) p4_4) (_root_.congr
        (congrArg HAdd.hAdd (id_apply p4_4)) (id_apply p4_4)))) p4_5) (El.eval_add p4_4 p4_4 p4_5))) (Eq.trans (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a =>
        legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto (Hom.id X + Hom.id X) J)) (Eq.trans (Hom.add_apply (Hom.id X) (Hom.id X) (El.eval p4_4 p4_5)) (_root_.congr (congrArg HAdd.hAdd (id_apply (El.eval p4_4 p4_5)))
        (id_apply (El.eval p4_4 p4_5)))))) (eq_self (El.eval p4_4 p4_5 + El.eval p4_4 p4_5)))), ker_block (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I => plot_fun fun J r x a => legal_auto X J)
        (hg := by exact fun I => plot_fun fun J r x a => legal_auto (Hom.id X + Hom.id X) J)]
    simp [u.two_ker]

theorem eval_lock (j : HFin k) : (u.pack k).Locks u (eval _ j) := by
  intro; ext
  rename_i p4_1 p4_2 p4_3
  exact of_eq_true
          (Eq.trans
            (_root_.congr
              (congrArg Eq
                (Eq.trans (comp_apply (eval (fun x => X) j) (block fun x => u.w p4_2) p4_3)
                  (eval_block (_root_.id fun I => plot_fun fun J r x a => legal_auto X J)
                    (_root_.id fun I => plot_fun fun J r x a => legal_auto X J)
                    (_root_.id fun I => plot_fun fun J r x a => legal_auto (u.w p4_2) J))))
              (comp_apply (u.w p4_2) (eval (fun x => X) j) p4_3))
            (eq_self (apply (u.w p4_2) (El.eval p4_3 j))))

theorem key_lock (j : HFin k) : u.Locks (u.pack k) (key X j) := by
  classical
  intro; ext; (rename_i p4_1 p4_2 p4_3 p4_4; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (congrFun' (congrArg El.eval (comp_apply (single (fun x => X) j) (u.w p4_2) p4_3)) p4_4) eval_single)) (Eq.trans (congrFun'
    (congrArg El.eval (Eq.trans (comp_apply (block fun x => u.w p4_2) (single (fun x => X) j) p4_3) (block_single (_root_.id fun I => plot_fun fun J r x a => legal_auto X J) (_root_.id fun I => plot_fun fun J r x a => legal_auto X J)
    (_root_.id fun I => plot_fun fun J r x a => legal_auto (u.w p4_2) J)))) p4_4) eval_single)) (eq_self (if p4_4 = j then apply (u.w p4_2) p4_3 else 0))))

theorem stable_board (p) : (u.pack k).Stable ((board X).atSet p) := by
  intro
  simp only [pack,board]
  rw [image_block_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I => plot_fun fun J r x a => legal_auto X J)
    (hg := by rename_i p4_1 p4_2; exact fun I => plot_fun fun J r x a => legal_auto (u.w p4_2) J)
    (hU := by exact fun I => plot_fun (α := fun i => NSA.Obj.El (HFin k)) (β := fun i x => Obj.Sub X) fun J r x a => @plot_ite _ (fun i => Obj.Sub X) _ _ (fun i => x i ∈ p) (fun i => Classical.propDecidable (x i ∈ p)) _ _ (Plot.app
                (α := fun i => Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J) (Plot.app (α := fun i => NSA.Obj.El (HFin k)) (β := fun i x => NSA.Obj.El (fixed Prop)) (legal_ieval_const p J) a)) (legal_auto ⊤ J)
                (legal_auto ⊥ J))]
  exact Sub.pi_mono (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hV := by exact fun I => plot_fun (α := fun i => NSA.Obj.El (HFin k)) (β := fun i x => Obj.Sub X) fun J r x a => @plot_ite _ (fun i => Obj.Sub X) _ _
                                                                                                 (fun i => x i ∈ p) (fun i => Classical.propDecidable (x i ∈ p)) _ _ (Plot.app (α := fun i => Hy Prop) (β := fun i x => Prop) (f := fun x =>
                                                                                                 Truth) (legal_truth J) (Plot.app (α := fun i => NSA.Obj.El (HFin k)) (β := fun i x => NSA.Obj.El (fixed Prop)) (legal_ieval_const p J) a))
                                                                                                 (legal_auto ⊤ J) (legal_auto ⊥ J)) (fun i => by split <;> simp)

theorem stable_left (i) : (u.pack k).Stable (left X i) := u.stable_board _

variable {u}

theorem strum_oak {F} (oak : (u.pack k).Oak F) : (u.pack k).Oak (strum c F) := by
  refine ⟨(axis c X).within oak.within, fun a => ((oak.via a).plus ?_).plus ?_⟩
  · intro t
    obtain ⟨p,e,-⟩ := (pitch c X (k:=k)).cut t
    rw [e]; exact u.stable_board p a
  · intro t
    obtain ⟨p,e,-⟩ := (bass c X (k:=k)).cut t
    rw [e]; exact u.stable_board p a

end Beat

theorem chord_ext {f g : Stage X k ⟶ₕ Stage Z m}
    (eq : ∀ i j, (eval _ i).comp (f.comp (key X j)) = (eval _ i).comp (g.comp (key X j))) :
    f = g :=
  pi_left_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) fun j => pi_ext fun i => eq i j

namespace Rig
variable (r : Rig I D c X Z) (M : Choir I D m)

theorem entry (i) (j : HFin k) :
    (Hom.eval _ i).comp ((r.run k M).comp (key X j)) = r.eval (M i (hval j)) := by
  rw [←Hom.comp_assoc,run,eval_comp_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J)
    (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi J) (legal_auto (HFin k) J)) (plot_proof fun i => ‹Scale.Small G (HFin k)›)) (legal_auto Z J)) (plot_fun fun J_1 r x a =>
                legal_auto X J_1)) (plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (legal_eval r J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (fixed ℕ) J_1)) (legal_auto (Play I D) J_1)) (Plot.app
    (legal_ieval_const M J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J_1) a_1))))),key,copi_comp_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)
    (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_eval r J) (Plot.app (legal_ieval_const (ieval M i) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J) a))))]

theorem eval_lock (a) : r.u.Locks r.v (r.eval a) := r.lock _ _ _

theorem run_lock : (r.u.pack k).Locks (r.v.pack m) (r.run k M) := by
  intro a
  refine chord_ext fun i j => ?_
  rw [Hom.comp_assoc, ←r.u.key_lock,←Hom.comp_assoc (r.run ..),←Hom.comp_assoc,entry,
      Hom.comp_assoc, ←Hom.comp_assoc, r.v.eval_lock, Hom.comp_assoc, entry, eval_lock]

end Rig
end OAI.NumberTheory.EllipticRank.SAM
