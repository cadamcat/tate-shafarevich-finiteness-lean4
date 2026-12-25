-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Seat
public import OAI.NumberTheory.EllipticRank.HX.SpellMatrix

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

scoped instance small_top {G : Scale} (K : NSA.Obj.{0}) [h : G.Small K] :
    (⊤ : Obs G).q.Small K := h

namespace Seat
variable (a : p.Seat)

/-- One coordinate of a tube. -/
def atKey (j : p.tests) (k : p.K) : a.src j ⟶ₕ a.X :=
  (Hom.eval _ k).comp (a.tube j)

theorem atKey_pow (j : p.tests) (k : p.K) :
    (a.pow I).atKey j k = (a.atKey j k).pow I := by
  ext
  rename_i p4_1 p4_2 p4_3 p4_4
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (congrFun'
                      (congrArg Obj.El.eval
                        (Eq.trans
                          (Hom.comp_apply (Hom.eval (fun i => Obj.pow a.X I) k)
                            (Hom.comp (Obj.powSwap a.X p.K I).hom (Hom.pow (a.tube j) I)) p4_3)
                          (congrArg (Hom.apply (Hom.eval (fun i => Obj.pow a.X I) k))
                            (Hom.comp_apply (Obj.powSwap a.X p.K I).hom (Hom.pow (a.tube j) I) p4_3))))
                      p4_4)
                    (Obj.powSwap_eval (Hom.apply (Hom.pow (a.tube j) I) p4_3) k p4_4))
                  (congrFun' (congrArg Obj.El.eval (Hom.eval_pow (a.tube j) p4_3 p4_4)) k)))
              (Eq.trans (Hom.eval_pow (Hom.comp (Hom.eval (fun i => a.X) k) (a.tube j)) p4_3 p4_4)
                (Hom.comp_apply (Hom.eval (fun i => a.X) k) (a.tube j) (Obj.El.eval p4_3 p4_4))))
            (eq_self (Obj.El.eval (Hom.apply (a.tube j) (Obj.El.eval p4_3 p4_4)) k)))

end Seat

theorem compatible_lift {a b : p.Seat} {j : p.tests} {f : a.X ⟶ₕ b.X}
    {g : a.src j ⟶ₕ b.src j}
    (e : ∀ k, f.comp (a.atKey j k) = (b.atKey j k).comp g) :
    (f.pow p.K).comp (a.tube j) = (b.tube j).comp g := by
  ext x k
  simp
  exact Eq.mp
          (congr
            (congrArg Eq
              (Eq.trans (Hom.comp_apply f (Hom.comp (Hom.eval (fun i => a.X) k) (a.tube j)) x)
                (congrArg (Hom.apply f) (Hom.comp_apply (Hom.eval (fun i => a.X) k) (a.tube j) x))))
            (Eq.trans (Hom.comp_apply (Hom.comp (Hom.eval (fun i => b.X) k) (b.tube j)) g x)
              (Hom.comp_apply (Hom.eval (fun i => b.X) k) (b.tube j) (Hom.apply g x))))
          (congrArg (fun h => Hom.apply h x) (e k))

namespace Moves
variable (a : p.Seat)

theorem eval (i : I) : Moves (a.pow I) a (Hom.eval _ i) where
  clean := .spell (.eval ..) (a.pow I).bare a.bare
  guards j := by ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval (fun i => a.X) i) (Hom.pow (a.guardMap j) I) p4_3) (Hom.eval_pow (a.guardMap j) p4_3 i))) (Hom.comp_apply
    (a.guardMap j) (Hom.eval (fun i => a.X) i) p4_3)) (eq_self (Hom.apply (a.guardMap j) (Obj.El.eval p4_3 i)))))
  lift j :=
    ⟨Hom.eval _ i, .spell (.eval ..) ((a.pow I).bare_src j) (a.bare_src j),
      compatible_lift fun k => by
        rw [Seat.atKey_pow]
        ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval (fun i => a.X) i) (Hom.pow (Seat.atKey a j k) I) p4_3) (Hom.eval_pow (Seat.atKey a j k) p4_3 i))) (Hom.comp_apply
          (Seat.atKey a j k) (Hom.eval (fun i => a.src j) i) p4_3)) (eq_self (Hom.apply (Seat.atKey a j k) (Obj.El.eval p4_3 i)))))⟩

theorem single (i : I) : Moves a (a.pow I) (Hom.single (fun _ => a.X) i) where
  clean := .spell (.single (hA := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.X J) ..) a.bare (a.pow I).bare
  guards j := by
    ext x
    simp [Seat.pow,Hom.pow_single]
  lift j :=
    ⟨Hom.single (fun _ => a.src j) i, .spell (.single (hA := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto (a.src j) J) ..) (a.bare_src j) ((a.pow I).bare_src j),
      compatible_lift fun k => by
        rw [Seat.atKey_pow]
        ext x
        simp [Hom.pow_single]⟩

/-- Integer matrix actions are moves: spelled (so clean); lift to
  tube sources via the same matrix. -/
theorem actZ {D : Scale} [D.Small I] [D.Small J] (h : D ≤ z.G) (F : D.MatZ I J) :
    Moves (a.pow J) (a.pow I) (Hom.actZ h a.X F) where
  clean := .spell (.actZ ..) (a.pow J).bare (a.pow I).bare
  guards i := (Hom.actZ_natural h (a.guardMap i) F).symm
  lift j :=
    ⟨Hom.actZ h (a.src j) F,
      .spell (.actZ ..) ((a.pow J).bare_src j) ((a.pow I).bare_src j),
      compatible_lift fun k => by rw [Seat.atKey_pow,Seat.atKey_pow,Hom.actZ_natural]⟩

theorem add {b c : p.Seat} {f g : b.X ⟶ₕ c.X} (h : Moves b c f) (k : Moves b c g) :
    Moves b c (f+g) where
  clean := h.clean.add k.clean b.bare c.bare
  guards i := calc
    _ = f.comp (b.guardMap i) + g.comp (b.guardMap i) := by ext; simp
    _ = _ := by rw [h.guards,k.guards]; ext; simp
  lift j := by
    obtain ⟨_,hf,ef⟩ := h.lift j
    obtain ⟨_,hg,eg⟩ := k.lift j
    refine ⟨_,hf.add hg (b.bare_src j) (c.bare_src j),?_⟩
    rw [Hom.pow_add]
    calc
      _ = (f.pow p.K).comp (b.tube j) + (g.pow p.K).comp (b.tube j) := by ext; simp
      _ = _ := by rw [ef,eg]; ext; simp
