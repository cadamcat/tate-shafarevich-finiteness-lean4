-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Trace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

variable (p)

theorem engine_comp {D : Wire} (g : Little.Arr B D) (f : Little.Arr A B) :
    run p (g.comp f) = (run p g).comp (run p f) := Little.run_comp ..

theorem engine_add (f g : Little.Arr A B) :
    run p (f+g) = run p f + run p g := Little.run_add ..

theorem engine_zero : run p (0 : Little.Arr A B) = 0 := Little.run_zero ..

theorem engine_id : run p (Little.id A) = Hom.id _ := Little.run_id ..

variable {p}

/-- Pair two pointers. -/
def fork (F : Pointer p A) (H : Pointer p B) : Pointer p (Little.prod A B) :=
  (run p (Little.inl ..)).comp F + (run p (Little.inr ..)).comp H

theorem legal_fork : Legal (fork (p:=p) (A:=A) (B:=B)) := by unfold fork; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto p.V J_1)) (legal_auto
                                                               (Little.on (high z) p.V (Little.prod A B)) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto p.V J_1)) (legal_auto (Little.on
                                                               (high z) p.V A) J_1)) (legal_auto (Little.on (high z) p.V (Little.prod A B)) J_1)) (legal_auto (run p (Little.inl A B)) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                               (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto p.V J_1)) (legal_auto (Little.on
  (high z) p.V B) J_1)) (legal_auto (Little.on (high z) p.V (Little.prod A B)) J_1)) (legal_auto (run p (Little.inr A B)) J_1)) ‹Plot x_1›)

theorem fork_passable {F : Pointer p A} {H : Pointer p B} (h : Passable F) (k : Passable H) :
    Passable (fork F H) :=
  ((moves_run _).comp h).add ((moves_run _).comp k)

variable (F : Pointer p A) (H : Pointer p B)

theorem fork_fst : (run p (Little.fst A B)).comp (fork F H) = F := by
  apply Hom.ext
  intro x
  rw [fork,Hom.comp_apply,Hom.add_apply,Hom.apply_add,
      ← Hom.comp_apply, ← Hom.comp_assoc, ← engine_comp, Little.inl, Little.fst_pair, engine_id,
      Hom.id_comp, ← Hom.comp_apply, ← Hom.comp_assoc, ← engine_comp, Little.inr,
      Little.fst_pair, engine_zero, Hom.comp_apply, Hom.zero_apply, add_zero]

theorem fork_snd : (run p (Little.snd A B)).comp (fork F H) = H := by
  apply Hom.ext
  intro x
  rw [fork,Hom.comp_apply,Hom.add_apply,Hom.apply_add,
      ← Hom.comp_apply, ← Hom.comp_assoc, ← engine_comp, Little.inl, Little.snd_pair,
      engine_zero,Hom.comp_apply,Hom.zero_apply,zero_add,
      ← Hom.comp_apply,← Hom.comp_assoc, ← engine_comp, Little.inr,
      Little.snd_pair,engine_id,Hom.id_comp]

theorem fork_eta (R : Pointer p (Little.prod A B)) :
    R = fork ((run p (Little.fst A B)).comp R) ((run p (Little.snd A B)).comp R) := by
  rw [fork, ← Hom.comp_assoc, ← engine_comp, ← Hom.comp_assoc, ← engine_comp]
  nth_rw 1 [← Hom.id_comp R, ← engine_id, ← Little.sum_id, engine_add]
  exact Hom.ext fun x => by simp

theorem fork_ext {R S : Pointer p (Little.prod A B)}
    (l : (run p (Little.fst A B)).comp R = (run p (Little.fst A B)).comp S)
    (r : (run p (Little.snd A B)).comp R = (run p (Little.snd A B)).comp S) :
    R = S :=
  calc
    _ = _ := fork_eta R
    _ = _ := congrArg₂ fork l r
    _ = _ := (fork_eta S).symm
