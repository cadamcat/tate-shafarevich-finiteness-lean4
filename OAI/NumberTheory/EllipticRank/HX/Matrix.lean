-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.SumHom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Obj

abbrev pow (X : C.Obj) (I : NSA.Obj.{0}) [G.Small I] : C.Obj := Πₕ _ : I, X

theorem legal_pow : Legal (@pow G kx C) := by unfold pow; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (legal_pi J_2) (Plot.app (Plot.asLegal a_1 J_2)
                                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_proof fun i => x_2 i)) (plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))

abbrev Sub.pow {X : C.Obj} (U : X.Sub) (I : NSA.Obj.{0}) [G.Small I] : (X.pow I).Sub :=
  .pi fun _ => U

theorem Sub.legal_pow : Legal (@Sub.pow G kx C) := by unfold Sub.pow; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                        (Plot.app (legal_pi J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_proof fun i => x_3 i)) (plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                        (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))))) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))

end Obj

namespace Hom
open Obj

variable {X Y Z : C.Obj}

def pow (f : X ⟶ₕ Y) (I : NSA.Obj.{0}) [G.Small I] : X.pow I ⟶ₕ Y.pow I :=
  block fun _ => f

theorem legal_pow : Legal (@pow G kx C) := by unfold pow; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                (Plot.app (Plot.app (Plot.app (Plot.app (legal_block J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_proof fun i => x_4 i)) (plot_fun
                                                fun J_5 r_4 x_5 a_5 => Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_fun fun J r x a => Plot.app (Plot.asLegal a_1 J) (Plot.app (legal_ieval_const r_1 J) (Plot.app
                                                (legal_ieval_const r_2 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.asLegal a_2 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))

variable [G.Small I] [G.Small J] [G.Small K] {A : I → C.Obj} {B : J → C.Obj} {D : K → C.Obj}

@[simp] theorem eval_pow (f : X ⟶ₕ Y) (x : (X.pow I).El s) (i : I) :
    (f.pow I x).eval i = f (x.eval i) := eval_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
      (hg := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) ..

@[simp] theorem pow_single (f : X ⟶ₕ Y) (x : X.El s) (i : I) :
    f.pow I (single (fun _ => X) i x) = single (fun _ => Y) i (f x) := block_single (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
      (hf := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) ..

theorem pow_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    (g.pow I).comp (f.pow I) = (g.comp f).pow I := by ext; simp

@[simp] theorem pow_id : (id X).pow I = id _ := by ext; simp
@[simp] theorem pow_zero : (0 : X ⟶ₕ Y).pow I = 0 := by ext; simp

theorem pow_add (f g : X ⟶ₕ Y) : (f+g).pow I = f.pow I + g.pow I := by ext; simp
theorem pow_neg (f : X ⟶ₕ Y) : (-f).pow I = -(f.pow I) := by ext; simp
theorem pow_sub (f g : X ⟶ₕ Y) : (f-g).pow I = f.pow I - g.pow I := by ext; simp

@[simp] theorem pow_preimage (f : X ⟶ₕ Y) (V : Y.Sub) :
    (f.pow I).preimage (V.pow I) = (f.preimage V).pow I := preimage_block_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
      (hg := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) (hV := by exact fun I_1 => plot_fun fun J r x a => legal_auto V J) ..

@[simp] theorem pow_image (f : X ⟶ₕ Y) (U : X.Sub) :
    (f.pow I).image (U.pow I) = (f.image U).pow I := image_block_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
      (hg := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto U J) ..

@[simp] theorem pow_ker (f : X ⟶ₕ Y) : (f.pow I).ker = f.ker.pow I := ker_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
  (hg := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) ..
@[simp] theorem pow_range (f : X ⟶ₕ Y) : (f.pow I).range = f.range.pow I := range_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
  (hg := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) ..

/-- Matrix with rows indexed by target, columns by source. -/
def matrix (m : ∀ j i, A i ⟶ₕ B j) : (Obj.pi A) ⟶ₕ (Obj.pi B) :=
  pi fun j => copi (m j)

theorem legal_matrix : Legal (@matrix G kx C) := by unfold matrix; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                      fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app
                                                      (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                      (plot_id J_6)))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app
                                                      (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6)
                                                      (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (Plot.app (Plot.asLegal a_4 J_6) (Plot.app
                                                      (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (Plot.asLegal a_5 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (plot_fun
  fun J_7 r_6 x_7 a_7 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7)
  (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4
  (ieval r_5 (ieval r_6 i))))))) (Plot.app (Plot.app (Plot.asLegal a_5 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))) a_7)) (Plot.app (Plot.asLegal a_4 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.asLegal a_6 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))) a_7))

/-- Extract a matrix entry (target first). `matrix_entry`, `entry_matrix`:
  matrix calculus is exact on legal families. -/
def entry (f : (Obj.pi A) ⟶ₕ (Obj.pi B)) (j : J) (i : I) : A i ⟶ₕ B j :=
  (eval B j).comp (f.comp (single A i))

theorem legal_entry : Legal (@entry G kx C) := by unfold entry; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                    fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 => plot_fun fun J_8 r_7 x_8 a_8 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_8)
                                                    (Plot.app (Plot.app (Plot.asLegal a_4 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app
                                                    (legal_ieval_const r_7 J_8) (plot_id J_8)))))) a_8)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_8) (Plot.app (Plot.asLegal a_1 J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app
                                                    (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8)
                                                    (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i))))))) (plot_fun fun J r x a => Plot.app
                                                    (Plot.app (Plot.asLegal a_5 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r J)
                                                    (plot_id J)))))) a))) (Plot.app (Plot.app (Plot.asLegal a_5 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8)
                                                    (plot_id J_8))))) (Plot.app (Plot.asLegal a_7 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_8) (Plot.app
                                                    (Plot.asLegal a_1 J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app
                                                    (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5
                                                    (ieval r_6 (ieval r_7 i))))))) (Plot.app (Plot.asLegal a_5 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8)
                                                    (plot_id J_8)))))) (Plot.app (Plot.asLegal a_7 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_8) (Plot.app
  (Plot.app (Plot.asLegal a_4 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))) a_8)) (Plot.app (Plot.app
  (Plot.app (Obj.legal_pi J_8) (Plot.app (Plot.asLegal a J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app
  (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5
  (ieval r_6 (ieval r_7 i)))))))) (Plot.app (Plot.asLegal a_4 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))
  (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_8) (Plot.app (Plot.asLegal a_1 J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8)
  (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i))))))) (Plot.app
  (Plot.asLegal a_5 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))) (Plot.app (Plot.asLegal a_6 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app
  (legal_ieval_const r_7 J_8) (plot_id J_8))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J_8) (Plot.app (Plot.asLegal a J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app
  (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8)
  (plot_id J_8))))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))))) (Plot.app (Plot.asLegal a_4 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8)
  (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))) a_8))

variable {m : ∀ j i, A i ⟶ₕ B j}

theorem eval_matrix [s.q.Small I] {x : (Obj.pi A).El s} {j : J}
    (hA : Legal A) (hB : Legal B) (hm : Legal m) :
    (matrix m x).eval j = ∑ₑ i, m j i (x.eval i) := by rw [matrix, eval_pi (hA := by exact fun I => hB I) (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi J_1)
                                                                                                                      (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small G I›)) (Plot.app (hB J_1) a)) (hA J_1)) (Plot.app
                                                         (hm J_1) a)), copi_apply (hA := by exact fun I => hA I) (hf := by exact fun I_1 => Plot.app (hm I_1) (legal_auto j I_1))]

@[simp] theorem eval_matrix_single {j : J} {i : I} {x : (A i).El s}
    (hA : Legal A) (hB : Legal B) (hm : Legal m) :
    (matrix m (single A i x)).eval j = m j i x := by rw [matrix, eval_pi (hA := by exact fun I => hB I) (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi J_1)
                                                                                                                    (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small G I›)) (Plot.app (hB J_1) a)) (hA J_1)) (Plot.app
                                                       (hm J_1) a)), copi_single (hA := by exact fun I => hA I) (hf := by exact fun I_1 => Plot.app (hm I_1) (legal_auto j I_1))]

variable (f g : (Obj.pi A) ⟶ₕ (Obj.pi B)) (j : J) (i : I)

theorem entry_apply (x : (A i).El s) :
    f.entry j i x = (f (single A i x)).eval j := by simp [entry]

@[simp] theorem entry_zero : (0 : Obj.pi A ⟶ₕ Obj.pi B).entry j i = 0 := by
  ext; simp [entry_apply]

@[simp] theorem entry_add : (f+g).entry j i = f.entry j i + g.entry j i := by
  ext; simp [entry_apply]

@[simp] theorem entry_neg : (-f).entry j i = -(f.entry j i) := by
  ext; simp [entry_apply]

@[simp] theorem entry_sub : (f-g).entry j i = f.entry j i - g.entry j i := by
  ext; simp [entry_apply]

@[simp] theorem entry_id_self (hA : Legal A) :
    (id (Obj.pi A)).entry i i = id _ := by ext; rw [entry_apply, id_apply, eval_single_self (hA := by exact fun I => hA I), id_apply]

@[simp] theorem entry_id_of_ne {i' i : I} (h : i' ≠ i) (hA : Legal A) :
    (id (Obj.pi A)).entry i' i = 0 := by ext; rw [entry_apply, id_apply, eval_single_of_ne (hA := by exact fun I => hA I) h, zero_apply]

theorem entry_id [DecidableEq I] {i' i : I} :
    (id (X.pow I)).entry i' i = if i' = i then id X else 0 := by
  split
  · subst i'; rw [entry_id_self (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]
  · rw [entry_id_of_ne (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) ‹_›]

theorem entry_ext {f g : (Obj.pi A) ⟶ₕ (Obj.pi B)}
    (h : ∀ j i, f.entry j i = g.entry j i) (hA : Legal A) : f = g :=
  pi_left_ext (hA := by exact fun I => hA I) fun i => pi_ext (fun j => h j i)

@[simp] theorem entry_matrix {j : J} {i : I}
    (hA : Legal A) (hB : Legal B) (hm : Legal m) :
    (matrix m).entry j i = m j i := by ext; rw [entry_apply, eval_matrix_single (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hm := by exact fun I => hm I)]

@[simp] theorem matrix_entry {f : (Obj.pi A) ⟶ₕ (Obj.pi B)}
    (hA : Legal A) (hB : Legal B) : matrix f.entry = f :=
  entry_ext (hA := by exact fun I => hA I) fun _ _ => entry_matrix (hA := by exact fun I => hA I) (hB := by exact fun I => hB I)
    (hm := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry I_1) (legal_auto I I_1)) (legal_auto J I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_proof fun i => ‹Scale.Small G J›))
                (hA I_1)) (hB I_1)) (legal_auto f I_1)) ..

/-- Elementwise matrix calculus where even the observation supports the arity. -/
theorem eval_eq [s.q.Small I] (x : (Obj.pi A).El s)
    (hA : Legal A) (hB : Legal B) :
    (f x).eval j = ∑ₑ i, f.entry j i (x.eval i) := by rw [← eval_matrix (hA := by exact fun I => hA I) (hB := by exact fun I => hB I)
                                                        (hm := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry I_1) (legal_auto I I_1)) (legal_auto J I_1)) (plot_proof fun i =>
                                                                    ‹Scale.Small G I›)) (plot_proof fun i => ‹Scale.Small G J›)) (hA I_1)) (hB I_1)) (legal_auto f I_1)), matrix_entry (hA := by exact fun I => hA I)
                                                        (hB := by exact fun I => hB I)]

theorem entry_comp {g : Obj.pi B ⟶ₕ Obj.pi D} {f : Obj.pi A ⟶ₕ Obj.pi B} {k : K} {i : I}
    (hA : Legal A) (hB : Legal B) (hD : Legal D) :
    (g.comp f).entry k i = ∑ₕ j, (g.entry k j).comp (f.entry j i) := by
  ext x
  rw [entry_apply, comp_apply, g.eval_eq (hA := by exact fun I => hB I) (hB := by exact fun I => hD I), sum_apply
    (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_1) (legal_auto (A i) J_1)) (Plot.app (hB J_1) a)) (legal_auto (D k) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry J_1) (legal_auto J J_1)) (legal_auto K J_1)) (plot_proof fun i => ‹Scale.Small G J›)) (plot_proof fun i => ‹Scale.Small G K›)) (hB J_1)) (hD J_1))
                (legal_auto g J_1)) (legal_auto k J_1)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_entry J_1) (legal_auto I J_1)) (legal_auto J J_1)) (plot_proof fun i =>
    ‹Scale.Small G I›)) (plot_proof fun i => ‹Scale.Small G J›)) (hA J_1)) (hB J_1)) (legal_auto f J_1)) a) (legal_auto i J_1)))]
  simp [entry_apply]

theorem matrix_comp {n : ∀ k j, B j ⟶ₕ D k}
    (hA : Legal A) (hB : Legal B) (hD : Legal D)
    (hm : Legal m) (hn : Legal n) :
    (matrix n).comp (matrix m) = matrix fun k i => ∑ₕ j, (n k j).comp (m j i) := by
  refine entry_ext (hA := by exact fun I => hA I) fun k i => ?_
  rw [entry_comp (hA := by exact fun I => hA I) (hB := by exact fun I => hB I) (hD := by exact fun I => hD I), entry_matrix (hA := by exact fun I => hA I) (hB := by exact fun I => hD I)
    (hm := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_2) (legal_auto J J_2)) (plot_proof fun i => ‹Scale.Small G J›)) (Plot.app (hA J_2) a_1))
                (Plot.app (hD J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) (plot_fun fun J_3 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_3) (Plot.app (hA J_3)
    (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (hB J_3) a_2)) (Plot.app (hD J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
    (legal_ieval_const r_1 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (hn J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) a_2)) (Plot.app (Plot.app
    (hm J_3) a_2) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))))]
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (sum.congr_simp (fun j => comp (entry (matrix n) k j) (entry (matrix m) j i))
                  (fun j => comp (n k j) (m j i))
                  (funext fun j =>
                    _root_.congr
                      (congrArg comp
                        (entry_matrix (_root_.id fun I => hB I) (_root_.id fun I => hD I)
                          (_root_.id fun I => hn I)))
                      (entry_matrix (_root_.id fun I => hA I) (_root_.id fun I => hB I)
                        (_root_.id fun I => hm I)))))
              (sum fun j => comp (n k j) (m j i)))
            (eq_self (sum fun j => comp (n k j) (m j i))))

@[simp] theorem entry_pow_comp (g : Y ⟶ₕ Z) (f : Obj.pi A ⟶ₕ Y.pow J) :
    ((g.pow J).comp f).entry j i = g.comp (f.entry j i) := by ext; simp [entry_apply]

@[simp] theorem entry_comp_pow (g : Y.pow I ⟶ₕ Obj.pi B) (f : X ⟶ₕ Y) :
    (g.comp (f.pow I)).entry j i = (g.entry j i).comp f := by ext; simp [entry_apply]

theorem entry_pow [DecidableEq I] (f : X ⟶ₕ Y) {i' i : I} :
    (f.pow I).entry i' i = if i' = i then f else 0 := by
  ext; rw [entry_apply, pow_single, eval_single]; split <;> simp

@[simp] theorem entry_block_comp {D : J → C.Obj} {g : ∀ j, B j ⟶ₕ D j} {f : Obj.pi A ⟶ₕ Obj.pi B}
    {j : J} {i : I}
    (hB : Legal B) (hD : Legal D) (hg : Legal g) :
    ((block g).comp f).entry j i = (g j).comp (f.entry j i) := by
  ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (entry_apply (comp (block g) f) j i p4_3) (Eq.trans (congrFun (congrArg El.eval (comp_apply (block g) f (apply (single A i) p4_3))) j)
    (eval_block (_root_.id fun I => hB I) (_root_.id fun I => plot_fun fun J_1 r x a => Plot.app (hD J_1) a) (_root_.id fun I => hg I))))) (Eq.trans (comp_apply (g j) (entry f j i) p4_3) (congrArg (apply (g j)) (entry_apply f j i p4_3))))
    (eq_self (apply (g j) (El.eval (apply f (apply (single A i) p4_3)) j)))))

@[simp] theorem entry_comp_block {D : I → C.Obj} {g : Obj.pi D ⟶ₕ Obj.pi B} {f : ∀ i, A i ⟶ₕ D i}
    {j : J} {i : I}
    (hA : Legal A) (hD : Legal D) (hf : Legal f) :
    (g.comp (block f)).entry j i = (g.entry j i).comp (f i) := by
  ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (entry_apply (comp g (block f)) j i p4_3) (congrFun (congrArg El.eval (Eq.trans (comp_apply g (block f) (apply (single (fun i => A i) i) p4_3))
    (congrArg (apply g) (block_single (_root_.id fun I => hA I) (_root_.id fun I => hD I) (_root_.id fun I => hf I))))) j))) (Eq.trans (comp_apply (entry g j i) (f i) p4_3) (entry_apply g j i (apply (f i) p4_3)))) (eq_self (El.eval (apply g
    (apply (single D i) (apply (f i) p4_3))) j))))

end Hom

end OAI.NumberTheory.RankCircuits.HX
