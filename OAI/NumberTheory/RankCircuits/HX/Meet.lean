-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Pi
public import OAI.NumberTheory.RankCircuits.HX.Image

/-!
# Product subspaces and meets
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


namespace Obj.Sub

/-- Product of subspaces. -/
def pi (U : ∀ i, (A i).Sub) : (Πₕ i, A i).Sub :=
  (Πₕ i, A i).hull (Zone.pi fun i => (U i).zone)

theorem legal_pi : Legal (@pi G kx C) := by unfold pi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (legal_hull J_3) (Plot.app
                                              (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                              (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                              (legal_ieval_const r_3 J_4) (plot_id J_4)))) a))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (legal_wire J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (legal_zone J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))) a)))

variable {U V : ∀ i, (A i).Sub}

theorem zone_pi (hA : Legal A) (hU : Legal U) :
    (pi U).zone = Zone.pi fun i => (U i).zone := by
  simp only [pi,hull]
  rw [piNum, if_pos hA, inf_eq_left.mpr, sup_eq_left.mpr]
  · exact Zone.pi_mono (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_zone J) (Plot.app (hA J) a)) (Plot.app
      (hU J) a)) (fun i => (U i).lo)
  · exact Zone.pi_mono (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a)) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_num J) (Plot.app (hA J) a)) (fun i => (U i).hi)

theorem eval_mem {x : (Πₕ i, A i).El s} (h : x ∈ₕ pi U) (i : I) : x.eval i ∈ₕ U i := by
  rw [pi,Obj.mem_hull] at h
  obtain ⟨p,k,hp,rfl⟩ := h
  rw [El.eval_view,view_mem]
  exact Zone.eval_mem k i


@[simp] theorem mem_pi [s.q.Small I] {x : (Πₕ i, A i).El s}
    (hA : Legal A) (hU : Legal U) :
    x ∈ₕ pi U ↔ ∀ i, x.eval i ∈ₕ U i := by
  induction x using El.ind with | view p hp =>
  simp only [El.eval_view, view_mem]
  rw [zone_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I), Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hA J) a))
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_zone J) (Plot.app (hA J) a)) (Plot.app (hU J) a))]

theorem pi_mono (h : ∀ i, U i ≤ V i)
    (hA : Legal A) (hV : Legal V) :
    pi U ≤ pi V := by
  rw [le_iff]; intro x hx
  rw [mem_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hV I)]
  exact fun i => h i (eval_mem hx i)

@[simp] theorem pi_bot :
    pi (fun i => (⊥ : (A i).Sub)) = ⊥ := by
  rw [eq_bot_iff,le_iff]
  intro x hx
  rw [mem_bot]
  ext i
  simpa using eval_mem hx i

@[simp] theorem pi_top (hA : Legal A) :
    pi (fun i => (⊤ : (A i).Sub)) = ⊤ := by
  ext; exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_pi (id fun I => hA I) (id fun I_1 => plot_fun fun J r x a => (Plot.app (legal_top J) (Plot.app (hA J) a :) :)))) (Eq.trans (forall_congr fun i =>
    eq_true mem_top) (implies_true (NSA.Obj.El I))))) (eq_true mem_top)) (iff_self True))

theorem pi_inf
    (hA : Legal A) (hU : Legal U) (hV : Legal V) :
    pi (fun i => U i ⊓ V i) = pi U ⊓ pi V := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_pi (id fun I => hA I) (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (legal_inf J) (Plot.app (hA J) a :) :) (Plot.app
    (hU J) a :) :) (Plot.app (hV J) a :) :)))) (Eq.trans (forall_congr fun i => propext mem_inf) (propext forall_and)))) (Eq.trans (propext mem_inf) (congr (congrArg And (propext (mem_pi (id fun I => hA I) (id fun I => hU I)))) (propext
    (mem_pi (id fun I => hA I) (id fun I => hV I)))))) (iff_self ((∀ (x : NSA.Obj.El I), contains (U x) (El.eval p4_2 x)) ∧ ∀ (x : NSA.Obj.El I), contains (V x) (El.eval p4_2 x)))))

end Obj.Sub


theorem Descends.diag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) :
    Descends X (Πₕ _ : I, X) (Knobs.diag I X.wire) := by
  apply Descends.mk'
  · rw [Obj.pi_num (hX := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]
    intro p hp
    rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => legal_auto X.wire J) (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto X.num J)]
    intro i
    rwa [Pin.eval, ← act_comp, Knobs.Coherent.eval_diag, act_id]
  · rw [Obj.pi_den]
    intro p hp
    rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => legal_auto X.wire J) (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto X.den J)]
    intro i
    rwa [Pin.eval, ← act_comp, Knobs.Coherent.eval_diag, act_id]

namespace Hom

def diag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) : X ⟶ₕ (Πₕ _ : I, X) :=
  (Descends.diag I X).hom

theorem legal_diag : Legal (@diag G kx C) := by unfold diag; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_2) a_2) (Plot.app
                                                  (Plot.app (Plot.app (Obj.legal_pi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1
                                                  (ieval r_1 i))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app
                                                  (Knobs.Coherent.legal_diag J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => kx.arity))
                                                  (Plot.app (Obj.legal_wire J_2) a_2))) (plot_proof fun i => Descends.diag (x (ieval r (ieval r_1 i))) (x_2 i))

@[simp] theorem eval_diag (x : X.El s) (i : I) : (diag I X x).eval i = x := by
  induction x using Obj.El.ind with | view p hp =>
  simp [diag]
  simp [Pin.eval, ← act_comp,Knobs.Coherent.eval_diag]

end Hom


def Obj.Sub.meet (U : I → X.Sub) : X.Sub :=
  (Hom.diag I X).preimage (pi U)

scoped notation3 "⋀ₕ " (...) ", " r:60:(scoped f => Obj.Sub.meet f) => r

namespace Obj.Sub

theorem legal_meet : Legal (@meet G kx C) := by unfold meet; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                  (Hom.legal_preimage J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_3) (Plot.app
                                                  (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1
                                                  (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app
                                                  (Plot.app (Plot.app (Hom.legal_diag J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                  (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1
  (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_3)

variable {U V : I → X.Sub}

@[simp] theorem mem_meet [s.q.Small I] {x : X.El s}
    (hU : Legal U) :
    x ∈ₕ (⋀ₕ i, U i) ↔ ∀ i, x ∈ₕ U i := by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Iff
                (Eq.trans (propext Hom.mem_preimage)
                  (Eq.trans
                    (propext
                      (mem_pi (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
                        (id fun I_1 => plot_fun fun J r x a => (Plot.app (hU J) a :))))
                    (forall_congr fun i => congrArg (contains (U i)) (Hom.eval_diag x i)))))
              (∀ (i : NSA.Obj.El I), contains (U i) x))
            (iff_self (∀ (i : NSA.Obj.El I), contains (U i) x)))

theorem meet_le (U : I → X.Sub) (i : I) : (⋀ₕ j, U j) ≤ U i := by
  intro s x hx
  rw [meet,Hom.mem_preimage] at hx
  simpa using eval_mem hx i

theorem le_meet {W : X.Sub} (h : ∀ i, W ≤ U i)
    (hU : Legal U) :
    W ≤ ⋀ₕ i, U i := by
  rw [le_iff]; intro x hx; rw [mem_meet (hU := by exact fun I => hU I)]; exact fun i => h i hx

theorem le_meet_iff {W : X.Sub} (hU : Legal U) :
    (W ≤ ⋀ₕ i, U i) ↔ ∀ i, W ≤ U i :=
  ⟨fun h i => h.trans (meet_le U i), fun h => le_meet (hU := by exact fun I => hU I) h⟩

theorem meet_mono (h : ∀ i, U i ≤ V i) (hV : Legal V) :
    (⋀ₕ i, U i) ≤ ⋀ₕ i, V i :=
  le_meet (hU := by exact fun I => hV I) fun i => (meet_le U i).trans (h i)


theorem leAt_meet_iff [s.q.Small I] {W : X.Sub}
    (hU : Legal U) :
    (W ⊆[s] ⋀ₕ i, U i) ↔ ∀ i, W ⊆[s] U i := by
  simp only [leAt_iff,mem_meet hU]; exact ⟨fun h i _ hx => h hx i, fun h _ hx i => h i hx⟩

@[simp] theorem meet_top : (⋀ₕ _ : I, (⊤ : X.Sub)) = ⊤ := by
  ext; exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_meet (id fun I_1 => plot_fun fun J r x a => legal_auto ⊤ J))) (Eq.trans (implies_congr (Eq.refl (NSA.Obj.El I)) (eq_true mem_top)) (implies_true
    (NSA.Obj.El I))))) (eq_true mem_top)) (iff_self True))

theorem meet_inf (hU : Legal U) (hV : Legal V) :
    (⋀ₕ i, (U i ⊓ V i)) = (⋀ₕ i, U i) ⊓ (⋀ₕ i, V i) := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Iff (Eq.trans (propext (mem_meet (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (legal_inf J) (legal_auto X J) :) (Plot.app (hU J) a :) :)
    (Plot.app (hV J) a :) :)))) (Eq.trans (forall_congr fun i => propext mem_inf) (propext forall_and)))) (Eq.trans (propext mem_inf) (congr (congrArg And (propext (mem_meet (id fun I => hU I)))) (propext (mem_meet (id fun I => hV I))))))
    (iff_self ((∀ (x : NSA.Obj.El I), contains (U x) p4_2) ∧ ∀ (x : NSA.Obj.El I), contains (V x) p4_2))))

theorem pi_eq_meet {U : ∀ i, (A i).Sub}
    (hA : Legal A) (hU : Legal U) :
    pi U = ⋀ₕ i, (Hom.eval A i).preimage (U i) := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Iff (propext (mem_pi (id fun I => hA I) (id fun I => hU I)))) (Eq.trans (propext (mem_meet (id fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app
    (Plot.app (Hom.legal_preimage J) (legal_auto (Obj.pi fun i => A i) J) :) (Plot.app (hA J) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J) :) (plot_proof fun i => ‹Scale.Small G I›) :)
    (hA J) :) a :) :) (Plot.app (hU J) a :) :)))) (forall_congr fun i => propext Hom.mem_preimage))) (iff_self (∀ (i : NSA.Obj.El I), contains (U i) (El.eval p4_2 i)))))

end Obj.Sub

theorem Hom.preimage_meet (f : X ⟶ₕ Y) {U : I → Y.Sub}
    (hU : Legal U) :
    f.preimage (⋀ₕ i, U i) = ⋀ₕ i, f.preimage (U i) := by
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (_root_.congr (congrArg Iff (Eq.trans (propext mem_preimage) (propext (Obj.Sub.mem_meet (_root_.id fun I => hU I))))) (Eq.trans (propext (Obj.Sub.mem_meet (_root_.id fun I_1 => plot_fun
    fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (legal_preimage J) (legal_auto X J) :) (legal_auto Y J) :) (legal_auto f J) :) (Plot.app (hU J) a :) :)))) (forall_congr fun i => propext mem_preimage))) (iff_self
    (∀ (i : NSA.Obj.El I), Obj.Sub.contains (U i) (apply f p4_2)))))

end OAI.NumberTheory.RankCircuits.HX
