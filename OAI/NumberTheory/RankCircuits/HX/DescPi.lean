-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.WirePi
public import OAI.NumberTheory.RankCircuits.HX.PiMap

/-!
# External maps on products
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


namespace Descends
open Obj

section
variable {f : ∀ i, kx.Arr X.wire (A i).wire}

theorem tuple (h : ∀ i, Descends X (A i) (f i))
    (hA : Legal A) (hf : Legal f) :
    Descends X (Πₕ i, A i) (Knobs.tuple f) := by
  apply mk'
  · intro x hx
    rw [pi_num (hX := by exact fun I => hA I),Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_num J) (Plot.app
      (hA J) a))]
    intro i; rw [Pin.eval_act_tuple (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hf := by exact fun I => hf I)]; exact (h i).num hx
  · intro x hx
    rw [pi_den,Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_den J) (Plot.app (hA J) a))]
    intro i; rw [Pin.eval_act_tuple (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hf := by exact fun I => hf I)]; exact (h i).den hx

theorem hom_tuple (h : ∀ i, Descends X (A i) (f i))
    (hA : Legal A) (hf : Legal f) :
    (tuple h hA hf).hom = Hom.pi (fun i => (h i).hom) := by
  ext x i; rw [Hom.eval_pi (hA := by exact fun I => hA I) (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_hom J) (legal_auto X J)) (Plot.app (hA J) a)) (Plot.app (hf J) a)) (plot_proof
    fun i => h (x i)))]
  induction x using El.ind with | view p hp =>
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans (congrFun (congrArg El.eval (hom_view (tuple h hA hf) p hp)) i)
                    (El.eval_view i (C.act (Knobs.tuple f) p) (num (tuple h hA hf) hp)))
                  (view.congr_simp (A i) (Pin.eval (C.act (Knobs.tuple f) p) i) (C.act (f i) p)
                    (Pin.eval_act_tuple
                      (_root_.id fun I_1 =>
                        plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))
                      (_root_.id fun I => hf I))
                    (num (eval A i) (num (tuple h hA hf) hp)))))
              (hom_view (h i) p hp))
            (eq_self
              (view (A i) (C.act (f i) p)
                (Pin.eval_act_tuple
                    (_root_.id fun I_1 =>
                      plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))
                    (_root_.id fun I => hf I) ▸
                  num (eval A i) (num (tuple h hA hf) hp)))))

end


section

variable {f : ∀ i, kx.Arr (A i).wire (B i).wire}

theorem block (h : ∀ i, Descends (A i) (B i) (f i))
    (hA : Legal A) (hB : Legal B) (hf : Legal f) :
    Descends (Πₕ i, A i) (Πₕ i, B i) (Knobs.block f) :=
  tuple (hA := by exact fun I => hB I) (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi fun i => ((fun i => A i) i).wire) J)) (Plot.app
                                                   (legal_wire J) (Plot.app (hA J) a))) (Plot.app (legal_wire J) (Plot.app (hB J) a))) (Plot.app (hf J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J)
    (legal_auto I J)) (plot_proof fun i => kx.arity)) (plot_fun fun J_1 r x a => Plot.app (legal_wire J_1) (Plot.app (hA J_1) a))) a)) (fun i => (h i).comp (eval A i))

theorem hom_block (h : ∀ i, Descends (A i) (B i) (f i))
    (hA : Legal A) (hB : Legal B) (hf : Legal f) :
    (block h hA hB hf).hom = Hom.block (fun i => (h i).hom) := by
  ext x i; rw [Hom.eval_block (hA := by exact fun I => hA I) (hB := by exact fun I => hB I)
    (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_hom J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hf J) a)) (plot_proof fun i => h (x i)))]
  induction x using El.ind with | view p hp =>
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans (congrFun (congrArg El.eval (hom_view (block h hA hB hf) p hp)) i)
                    (El.eval_view i (C.act (Knobs.block f) p) (num (block h hA hB hf) hp)))
                  (view.congr_simp (B i) (Pin.eval (C.act (Knobs.block f) p) i) (C.act (f i) (Pin.eval p i))
                    (Pin.eval_act_block
                      (_root_.id fun I_1 =>
                        plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))
                      (_root_.id fun I_1 =>
                        plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hB J) a))
                      (_root_.id fun I => hf I))
                    (num (eval B i) (num (block h hA hB hf) hp)))))
              (Eq.trans (congrArg (Hom.apply (hom (h i))) (El.eval_view i p hp))
                (hom_view (h i) (Pin.eval p i) (num (eval A i) hp))))
            (eq_self
              (view (B i) (C.act (f i) (Pin.eval p i))
                (Pin.eval_act_block
                    (_root_.id fun I_1 =>
                      plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))
                    (_root_.id fun I_1 =>
                      plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hB J) a))
                    (_root_.id fun I => hf I) ▸
                  num (eval B i) (num (block h hA hB hf) hp)))))

end

theorem single (A : I → C.Obj) (i : I) (hA : Legal A) :
    Descends (A i) (Πₕ i, A i) (Knobs.single (fun i => (A i).wire) i) := by
  apply mk' <;> intro x hx
  · rw [pi_num (hX := by exact fun I => hA I),Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_num J) (Plot.app
      (hA J) a))]
    intro j; by_cases h : j = i
    · subst j; rwa [Pin.eval_act_single_self (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))]
    · rw [Pin.eval_act_single_of_ne (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) h]; simp
  · rw [pi_den,Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_den J) (Plot.app (hA J) a))]
    intro j; by_cases h : j = i
    · subst j; rwa [Pin.eval_act_single_self (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))]
    · rw [Pin.eval_act_single_of_ne (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) h]; simp


theorem hom_single {i : I} (hA : Legal A) :
    (single A i hA).hom = Hom.single A i := by
  ext x j
  induction x using El.ind with | view p hp =>
  by_cases h : j = i
  · subst j; exact of_eq_true (Eq.trans (congr (f₁ := Eq (El.eval (Hom.apply (hom (single A i hA)) (view (A i) p hp)) i)) (f₂ := Eq (view (A i) p (Eq.ndrec (a := Pin.eval (s := ⊤) (W := fun i => wire (C := C) ((fun (i : NSA.Obj.El I) =>
    A i) i)) (C.act (Knobs.single (K := kx.toKnobs) (fun i => (A i).wire) i) p) i) (motive := fun p => Zone.contains (A i).num p) (num (X := pi (I := I) fun i => A i) (eval A i) (num (single A i hA) hp) : Zone.contains (s := ⊤) (A i).num
    (C.act (A := wire (C := C) (pi (I := I) fun i => A i)) (Knobs.eval (fun i => (A i).wire) i) (C.act (Knobs.single (K := kx.toKnobs) (fun i => (A i).wire) i) p))) (Pin.eval_act_single_self (_root_.id fun I_1 => plot_fun (α := fun i =>
    NSA.Obj.El I) (β := fun i x => kx.Wire) fun J r x a => Plot.app (α := fun i => HX.Obj C) (β := fun i x => kx.Wire) (legal_wire J) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (hA J) a)))))) (congrArg Eq (Eq.trans
    (Eq.trans (congrFun (β := fun i => Obj.El (A i) ⊤) (congrArg El.eval (hom_view (single A i hA) p hp)) i) (El.eval_view i (C.act (Knobs.single (K := kx.toKnobs) (fun i => (A i).wire) i) p) (num (single A i hA) hp))) (view.congr_simp
    (A i) (Pin.eval (s := ⊤) (W := fun i => wire (C := C) ((fun (i : NSA.Obj.El I) => A i) i)) (C.act (Knobs.single (K := kx.toKnobs) (fun i => (A i).wire) i) p) i) p (Pin.eval_act_single_self (_root_.id fun I_1 => plot_fun (α := fun i =>
    NSA.Obj.El I) (β := fun i x => kx.Wire) fun J r x a => Plot.app (α := fun i => HX.Obj C) (β := fun i x => kx.Wire) (legal_wire J) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (hA J) a))) (num (X := pi (I := I)
    fun i => A i) (eval A i) (num (single A i hA) hp))))) (Hom.eval_single_self (_root_.id fun I => hA I))) (eq_self (view (A i) p (Eq.ndrec (a := Pin.eval (s := ⊤) (W := fun i => wire (C := C) ((fun (i : NSA.Obj.El I) => A i) i)) (C.act
    (Knobs.single (K := kx.toKnobs) (fun i => (A i).wire) i) p) i) (motive := fun p => Zone.contains (A i).num p) (num (X := pi (I := I) fun i => A i) (eval A i) (num (single A i hA) hp) : Zone.contains (s := ⊤) (A i).num (C.act (A := wire
    (C := C) (pi (I := I) fun i => A i)) (Knobs.eval (fun i => (A i).wire) i) (C.act (Knobs.single (K := kx.toKnobs) (fun i => (A i).wire) i) p))) (Pin.eval_act_single_self (_root_.id fun I_1 => plot_fun (α := fun i => NSA.Obj.El I)
    (β := fun i x => kx.Wire) fun J r x a => Plot.app (α := fun i => HX.Obj C) (β := fun i x => kx.Wire) (legal_wire J) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (hA J) a)))))))
  · rw [Hom.eval_single_of_ne (hA := by exact fun I => hA I) h]
    simp
    rw [Pin.eval_act_single_of_ne (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) h]
    simp

theorem codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) :
    Descends (Πₕ _ : I, X) X (Knobs.codiag I X.wire) where
  num_image := by rw [pi_num (hX := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]; exact Zone.image_codiag_le ..
  den_image := Zone.image_codiag_le ..

end Descends

namespace Hom

def codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) :
    (Πₕ _ : I, X) ⟶ₕ X := (Descends.codiag I X).hom

theorem legal_codiag : Legal (@codiag G kx C) := by unfold codiag; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_2)
                                                      (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof
                                                      fun i => x_1 (ieval r_1 i))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_2) (Plot.app (Plot.app (Plot.app
                                                      (Knobs.legal_codiag J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => kx.arity))
                                                      (Plot.app (Obj.legal_wire J_2) a_2))) (plot_proof fun i => Descends.codiag (x (ieval r (ieval r_1 i))) (x_2 i))

@[simp] theorem codiag_single (i : I) (x : X.El s) :
    codiag I X (single (fun _ => X) i x) = x := by
  rw [← Descends.hom_single (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]
  induction x using Obj.El.ind with | view p hp =>
  have := G.small_hFinite I
  simp [codiag]
  rw [← act_comp, Knobs.Coherent.codiag_single]; simp

end Hom
end OAI.NumberTheory.RankCircuits.HX
