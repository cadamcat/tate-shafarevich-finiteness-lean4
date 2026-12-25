-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.MatrixZ
public import OAI.NumberTheory.EllipticRank.HX.Scalar
public import OAI.NumberTheory.EllipticRank.HX.Matrix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Scale

namespace Hom

variable {D : Scale} (h : D ≤ G) (X : C.Obj)
variable [G.Small I] [G.Small J] [G.Small K] [D.Small I] [D.Small J] [D.Small K]

/-- Integer matrix action on powers. The matrix can come from a coarser scale than
  the ambient one; `actZ_comp` etc. are exact. -/
def actZ (A : D.MatZ I J) : X.pow J ⟶ₕ X.pow I :=
  matrix fun i j => scalar X ((A i j).widen h)

theorem legal_actZ : Legal (fun I J h X => @actZ G kx C I J D h X) := by unfold actZ; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun
                                                                           fun J_4 r_3 x_4 a_4 => plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 => plot_fun fun J_8 r_7 x_8 a_8 => Plot.app
                                                                           (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_matrix J_8) (Plot.app (Plot.asLegal a_1 J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app
                                                                           (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app
                                                                           (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app (Plot.asLegal a J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app
                                                                           (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app
                                                                           (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (plot_proof fun i => x_5 (ieval r_5
                                                                           (ieval r_6 (ieval r_7 i))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_fun fun J r x a => Plot.app (Plot.asLegal a_3 J)
                                                                           (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app
                                                                           (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))) (plot_fun fun J_9 r_8 x_9 a => Plot.app (Plot.asLegal a_3 J_9) (Plot.app
                                                                           (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app
                                                                           (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (plot_fun fun J_9 r_8 x_9 a_9 => plot_fun fun J_10 r_9 x_10 a_10 => Plot.app
  (Plot.app (legal_scalar J_10) (Plot.app (Plot.asLegal a_3 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app
  (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))) (Plot.app (Plot.app (Integer.legal_widen J_10) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4
  (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 (ieval r_9 i)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_10) (Plot.app (Plot.asLegal a J_10) (Plot.app (legal_ieval_const r J_10)
  (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10)
  (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))))))))))) (Plot.app (Plot.asLegal a_1 J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app
  (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app
  (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))))) (plot_proof fun i => x_6 (ieval r_6 (ieval r_7 (ieval r_8 (ieval r_9 i)))))) (plot_proof fun i => x_7 (ieval r_7 (ieval r_8 (ieval r_9 i)))))
  (Plot.app (Plot.asLegal a_8 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))) (Plot.app (Plot.asLegal a_9 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))) a_10)))

@[simp] theorem entry_actZ (A : D.MatZ I J) (i j) :
    (actZ h X A).entry i j = scalar X ((A i j).widen h) := entry_matrix (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)
      (hm := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El J → Hom X X) fun J_1 r x a => plot_fun (α := fun i => NSA.Obj.El J) (β := fun i x => Hom X X) fun J_2 r x_1 a_1 => Plot.app (α := fun i =>
                  Integer G) (β := fun i x => Hom X X) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Integer G → Hom x x) (legal_scalar J_2) (legal_auto X J_2)) (x := fun i => Integer.widen h (A.entry (x (ieval r i)) (x_1 i)))
                  (Plot.app (α := fun i => Integer D) (β := fun i x => Integer G) (f := fun i => Integer.widen h) (Plot.app (α := fun i => D ≤ G) (β := fun i x => Integer D → Integer G) (Integer.legal_widen J_2) (x := fun i => h)
      (plot_proof (p := fun i => D ≤ G) fun i => h)) (Plot.app (α := fun i => NSA.Obj.El J) (β := fun i x => Integer D) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El J → Integer D) (Plot.app (α := fun i => MatZ D I J)
      (β := fun i x => NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Scale.Small D J) (β := fun i x => MatZ D I J → NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Scale.Small D I) (β := fun i x =>
      [inst : Scale.Small D J] → MatZ D I J → NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x =>
      [inst : Scale.Small D I] → [inst_1 : Scale.Small D x] → MatZ D I x → NSA.Obj.El I → NSA.Obj.El x → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x =>
      {J : Obj.{0}} → [inst : Scale.Small D x] → [inst_1 : Scale.Small D J] → MatZ D x J → NSA.Obj.El x → NSA.Obj.El J → Integer D) (MatZ.legal_entry J_2) (legal_auto I J_2)) (legal_auto J J_2)) (x := fun i => ‹Scale.Small D I›) (plot_proof
      (p := fun i => Scale.Small D I) fun i => ‹Scale.Small D I›)) (x := fun i => ‹Scale.Small D J›) (plot_proof (p := fun i => Scale.Small D J) fun i => ‹Scale.Small D J›)) (legal_auto A J_2)) (Plot.app (α := fun i => NSA.Obj.El ↑J_1)
      (β := fun i x => NSA.Obj.El I) (Plot.asLegal (α := fun i => NSA.Obj.El I) a J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2)))) a_1))) ..

@[simp] theorem actZ_zero : actZ h X (0 : D.MatZ I J) = 0 := by
  refine entry_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) fun i j => ?_
  rw [entry_actZ,entry_zero,←scalar_zero X]; rfl

@[simp] theorem actZ_add (A B : D.MatZ I J) :
    actZ h X (A + B) = actZ h X A + actZ h X B := by
  refine entry_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) fun i j => ?_
  rw [entry_actZ,entry_add,entry_actZ,entry_actZ,←scalar_add]; rfl

@[simp] theorem actZ_sub (A B : D.MatZ I J) :
    actZ h X (A - B) = actZ h X A - actZ h X B := by
  refine entry_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) fun i j => ?_
  rw [entry_actZ,entry_sub,entry_actZ,entry_actZ,←scalar_sub,MatZ.sub_entry]; rfl

@[simp] theorem actZ_neg (A : D.MatZ I J) : actZ h X (-A) = -(actZ h X A) := by
  rw [←zero_sub A,actZ_sub,actZ_zero,zero_sub]

@[simp] theorem actZ_comp (A : D.MatZ I J) (B : D.MatZ J K) :
    actZ h X (A.comp B) = (actZ h X A).comp (actZ h X B) := by
  refine entry_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) fun i k => ?_
  rw [entry_actZ,entry_comp (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1)
    (hD := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J),MatZ.comp_entry,scalar_widen_sum
    (hu := by exact fun I_1 => plot_fun fun J_1 r x a => (Plot.app (Plot.app (Integer.legal_mul J_1) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_1) (legal_auto I J_1) :) (legal_auto J J_1) :)
                                                            (plot_proof fun i => ‹Scale.Small D I›) :) (plot_proof fun i => ‹Scale.Small D J›) :) (legal_auto A J_1) :) (legal_auto i J_1) :) a :) :) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_1) (legal_auto J J_1) :) (legal_auto K J_1) :) (plot_proof fun i => ‹Scale.Small D J›) :) (plot_proof fun i => ‹Scale.Small D K›) :) (legal_auto B J_1) :) a :) (legal_auto k J_1) :) :))]
  refine sum_congr fun j => ?_
  rw [entry_actZ,entry_actZ,←scalar_mul]; rfl

theorem actZ_natural {X Y : C.Obj} (f : X ⟶ₕ Y) (A : D.MatZ I J) :
    (f.pow I).comp (actZ h X A) = (actZ h Y A).comp (f.pow J) := by
  refine entry_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) fun i j => ?_
  rw [entry_pow_comp,entry_comp_pow,entry_actZ,entry_actZ,scalar_natural]

@[simp] theorem eval_actZ_pick_comp (p : I → J) (hp : Legal p) (i : I) :
    (eval _ i).comp (actZ h X (MatZ.pick D p hp)) = eval _ (p i) := by
  refine pi_left_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) fun j => ?_
  rw [comp_assoc]
  change entry _ _ _ = _
  rw [entry_actZ,MatZ.pick_entry]
  classical
  ext
  simp (disch := fail) [eval_single]
  split <;> simp [show Integer.widen h 0 = 0 from rfl,show Integer.widen h 1 = 1 from rfl]

@[simp] theorem eval_actZ_pick (p : I → J) (hp : Legal p) (x : (X.pow J).El s) (i : I) :
    (actZ h X (MatZ.pick D p hp) x).eval i = x.eval (p i) := by
  have e := eval_actZ_pick_comp h X p hp i
  simpa [-eval_actZ_pick_comp] using congrArg (fun a : _ ⟶ₕ X => a x) e

@[simp] theorem actZ_id : actZ h X (MatZ.id D I) = id _ := by ext; simp [MatZ.id]

theorem eval_actZ [s.q.Small J] (A : D.MatZ I J) (x : (X.pow J).El s) (i : I) :
    (actZ h X A x).eval i = ∑ₑ j, scalar X ((A i j).widen h) (x.eval j) := eval_matrix (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)
      (hm := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El J → Hom X X) fun J_1 r x a => plot_fun (α := fun i => NSA.Obj.El J) (β := fun i x => Hom X X) fun J_2 r x_1 a_1 => Plot.app (α := fun i =>
                  Integer G) (β := fun i x => Hom X X) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Integer G → Hom x x) (legal_scalar J_2) (legal_auto X J_2)) (x := fun i => Integer.widen h (A.entry (x (ieval r i)) (x_1 i)))
                  (Plot.app (α := fun i => Integer D) (β := fun i x => Integer G) (f := fun i => Integer.widen h) (Plot.app (α := fun i => D ≤ G) (β := fun i x => Integer D → Integer G) (Integer.legal_widen J_2) (x := fun i => h)
      (plot_proof (p := fun i => D ≤ G) fun i => h)) (Plot.app (α := fun i => NSA.Obj.El J) (β := fun i x => Integer D) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => NSA.Obj.El J → Integer D) (Plot.app (α := fun i => MatZ D I J)
      (β := fun i x => NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Scale.Small D J) (β := fun i x => MatZ D I J → NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Scale.Small D I) (β := fun i x =>
      [inst : Scale.Small D J] → MatZ D I J → NSA.Obj.El I → NSA.Obj.El J → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x =>
      [inst : Scale.Small D I] → [inst_1 : Scale.Small D x] → MatZ D I x → NSA.Obj.El I → NSA.Obj.El x → Integer D) (Plot.app (α := fun i => Obj) (β := fun i x =>
      {J : Obj.{0}} → [inst : Scale.Small D x] → [inst_1 : Scale.Small D J] → MatZ D x J → NSA.Obj.El x → NSA.Obj.El J → Integer D) (MatZ.legal_entry J_2) (legal_auto I J_2)) (legal_auto J J_2)) (x := fun i => ‹Scale.Small D I›) (plot_proof
      (p := fun i => Scale.Small D I) fun i => ‹Scale.Small D I›)) (x := fun i => ‹Scale.Small D J›) (plot_proof (p := fun i => Scale.Small D J) fun i => ‹Scale.Small D J›)) (legal_auto A J_2)) (Plot.app (α := fun i => NSA.Obj.El ↑J_1)
      (β := fun i x => NSA.Obj.El I) (Plot.asLegal (α := fun i => NSA.Obj.El I) a J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2)))) a_1))) ..

end Hom
end OAI.NumberTheory.RankCircuits.HX
