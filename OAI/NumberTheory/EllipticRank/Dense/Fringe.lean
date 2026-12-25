-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Catalyst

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

omit [G.Small J] in
private lemma vanishing [Flat Y] (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (f : I → J → Y.El ⊤)
    (P : ∀ i k, f i a + (r i - r k) • f i (τ k) = 0)
    (Q : ∀ k, (∑ₑ i, f i (τ k)) = 0) :
    ∀ i j, f i j = 0 := by
  have fa (i) : f i a = 0 := by simpa using P i i
  have off (k i) (h : i ≠ k) : f i (τ k) = 0 := by
    apply Flat.smul_inj (sub_ne_zero.mpr (hr.ne h))
    simpa [fa] using P i k
  intro i j
  rcases cover j with rfl | ⟨k,rfl⟩
  · exact fa i
  by_cases h : i = k
  · subst i; exact (El.sum_eq_single k (off k)).symm.trans (Q k)
  · exact off k i h

/-- Row-augmented sample diagonal gives recovery of many copies of `A` by kernel inclusion. -/
lemma row_recovery [Flat Y] (A : X ⟶ₕ Y.pow J) (u v : X ⟶ₕ Y.pow I)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ x : X.El ⊤, ∀ i, (u x).eval i = (A x).eval a - r i • (A x).eval (τ i))
    (hv : ∀ x : X.El ⊤, ∀ i, (v x).eval i = (A x).eval (τ i))
    (lr : Legal r) :
    G.res (hcard I) * A.rank ≤ (rows (fun i => u + r i • v) v).rank := by
  rw [← rank_pow]
  apply rank_kernel
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_ker,rows,Hom.pair_apply] at hx
  have hf := congrArg El.fst hx
  have hg := congrArg El.snd hx
  have P (i k) :
      (A (x.eval i)).eval a + (r i - r k) • (A (x.eval i)).eval (τ k) = 0 := by
    rw [sub_smul, ← add_sub_assoc, add_sub_right_comm]
    exact Eq.mp
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (congrFun'
                      (congrArg El.eval
                        (Eq.trans
                          (Eq.trans
                            (congrFun'
                              (congrArg El.eval
                                (El.fst_pair (Hom.apply (Hom.block fun i => u + r i • v) x)
                                  (Hom.apply (Hom.copi fun x => v) x)))
                              i)
                            (Hom.eval_block (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
                              (id fun I_1 => plot_fun fun J r x a => legal_auto (pow Y I) J)
                              (id fun I_1 =>
                                plot_fun fun J r_1 x a =>
                                  Plot.app
                                    (Plot.app
                                      (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J))
                                        (legal_auto (pow Y I) J))
                                      (legal_auto u J))
                                    (Plot.app
                                      (Plot.app
                                        (Plot.app (Plot.app (legal_hsmul J) (legal_auto X J))
                                          (legal_auto (pow Y I) J))
                                        (Plot.app (lr J) a))
                                      (legal_auto v J)))))
                          (Eq.trans (Hom.add_apply u (r i • v) (El.eval x i))
                            (congrArg (HAdd.hAdd (Hom.apply u (El.eval x i)))
                              (smul_apply (r i) v (El.eval x i))))))
                      k)
                    (El.eval_add (Hom.apply u (El.eval x i)) (r i • Hom.apply v (El.eval x i)) k))
                  (congr (congrArg HAdd.hAdd ((fun x i => hu x i) (El.eval x i) k))
                    (Eq.trans (eval_smul (r i) (Hom.apply v (El.eval x i)) k)
                      (congrArg (HSMul.hSMul (r i)) ((fun x i => hv x i) (El.eval x i) k))))))
              (Eq.trans
                (congrFun'
                  (congrArg El.eval (Eq.trans (congrFun' (congrArg El.eval El.fst_zero) i) (El.eval_zero i)))
                  k)
                (El.eval_zero k)))
            (congrArg (fun z => El.eval (El.eval z i) k) hf)
  have Q (k) : (∑ₑ i, (A (x.eval i)).eval (τ k)) = 0 := by
    exact Eq.mp
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (congrFun'
                      (congrArg El.eval
                        (Eq.trans
                          (congrArg El.snd
                            (congrArg (El.pair (Hom.apply (Hom.block fun i => u + r i • v) x))
                              (Hom.copi_apply (id fun I_1 => plot_fun fun J r x a => legal_auto X J)
                                (id fun I_1 => plot_fun fun J r x a => legal_auto v J))))
                          (El.snd_pair (Hom.apply (Hom.block fun i => u + r i • v) x)
                            (El.sum fun i => Hom.apply v (El.eval x i)))))
                      k)
                    (El.eval_sum
                      (id fun I_1 =>
                        plot_fun fun J r x_1 a =>
                          Plot.app
                            (Plot.app
                              (Plot.app (Plot.app (Hom.legal_apply J) (legal_auto X J))
                                (legal_auto (pow Y I) J))
                              (legal_auto v J))
                            (Plot.app
                              (Plot.app
                                (Plot.app
                                  (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J))
                                    (plot_proof fun i => ‹Scale.Small G I›))
                                  (plot_fun fun J_1 r x a => legal_auto X J_1))
                                (legal_auto x J))
                              a))))
                  (El.sum.congr_simp (fun i => El.eval (Hom.apply v (El.eval x i)) k)
                    (fun i => El.eval (Hom.apply A (El.eval x i)) (τ k))
                    (funext fun i => (fun x i => hv x i) (El.eval x i) k))))
              (Eq.trans (congrFun' (congrArg El.eval El.snd_zero) k) (El.eval_zero k)))
            (congrArg (fun x => El.eval x k) hg)
  rw [Hom.mem_ker]
  ext i j
  simpa using vanishing r hr τ a cover _ P Q i j

open Hom (single)
/-- Dual: recovery by range inclusion. -/
lemma col_recovery [Flat Y] (A : X.pow J ⟶ₕ Y) (u v : X.pow I ⟶ₕ Y)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ x : X.El ⊤, ∀ i,
      u (single (fun _ => X) i x) =
      A (single (fun _ => X) a x) - r i • A (single (fun _ => X) (τ i) x))
    (hv : ∀ x : X.El ⊤, ∀ i,
      v (single (fun _ => X) i x) = A (single (fun _ => X) (τ i) x))
    (lr : Legal r) :
    G.res (hcard I) * A.rank ≤ (cols (fun i => u + r i • v) v).rank := by
  rw [← rank_pow]
  let C₀ := cols (fun i => u + r i • v) v
  let π := C₀.range.proj
  have : Flat C₀.range.quo := Flat.instQuo ..
  have kill z : π (C₀ z) = (0 : C₀.range.quo.El ⊤) := C₀.range.proj_eq_zero.mpr
    (Hom.mem_range.mpr ⟨_,rfl⟩)
  suffices h : π.comp (A.pow I) = 0 by
    unfold Hom.rank
    apply Sub.dim_mono
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    rw [← C₀.range.proj_eq_zero, ← Hom.comp_apply]
    simpa only [Hom.zero_apply] using Hom.congr h x
  refine Hom.pi_left_ext (hA := by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (pow X J) J_1) ?_
  intro i
  refine Hom.pi_left_ext (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) ?_
  intro j

  ext x
  let f i j := π (single (fun _ => Y) i (A (single (fun _ => X) j x)))
  have P (i k) : f i a + (r i - r k) • f i (τ k) = 0 := by
    rw [sub_smul, ← add_sub_assoc, add_sub_right_comm]
    exact id
            (Eq.mp
              (congrFun'
                (congrArg Eq
                  (Eq.trans
                    (Eq.trans
                      (congrArg (Hom.apply π)
                        (Eq.trans
                          (Eq.trans
                            (congrFun' (congrFun (congrArg Hom.apply (cols.eq_1 (fun i => u + r i • v) v)) ⊤)
                              (El.pair
                                (Hom.apply (single (fun x => pow X I) i)
                                  (Hom.apply (single (fun x => X) k) x))
                                0))
                            (Hom.copair_apply (Hom.block fun i => u + r i • v) (Hom.pi fun x => v)
                              (El.pair
                                (Hom.apply (single (fun x => pow X I) i)
                                  (Hom.apply (single (fun x => X) k) x))
                                0)))
                          (Eq.trans
                            (congr
                              (congrArg HAdd.hAdd
                                (Eq.trans
                                  (Eq.trans
                                    (congrArg (Hom.apply (Hom.block fun i => u + r i • v))
                                      (El.fst_pair
                                        (Hom.apply (single (fun x => pow X I) i)
                                          (Hom.apply (single (fun x => X) k) x))
                                        0))
                                    (Hom.block_single
                                      (id fun I_1 => plot_fun fun J r x a => legal_auto (pow X I) J)
                                      (id fun I_1 => plot_fun fun J r x a => legal_auto Y J)
                                      (id fun I_1 =>
                                        plot_fun fun J r_1 x a =>
                                          Plot.app
                                            (Plot.app
                                              (Plot.app (Plot.app (Hom.legal_add J) (legal_auto (pow X I) J))
                                                (legal_auto Y J))
                                              (legal_auto u J))
                                            (Plot.app
                                              (Plot.app
                                                (Plot.app (Plot.app (legal_hsmul J) (legal_auto (pow X I) J))
                                                  (legal_auto Y J))
                                                (Plot.app (lr J) a))
                                              (legal_auto v J)))))
                                  (Eq.trans
                                    (Eq.trans
                                      (congrArg (Hom.apply (single (fun i => Y) i))
                                        (Eq.trans
                                          (Hom.add_apply u (r i • v) (Hom.apply (single (fun x => X) k) x))
                                          (congr (congrArg HAdd.hAdd ((fun x i => hu x i) x k))
                                            (Eq.trans
                                              (smul_apply (r i) v (Hom.apply (single (fun x => X) k) x))
                                              (congrArg (HSMul.hSMul (r i)) ((fun x i => hv x i) x k))))))
                                      (Hom.apply_add (single (fun i => Y) i)
                                        (Hom.apply A (Hom.apply (single (fun x => X) a) x) -
                                          r k • Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x))
                                        (r i • Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x))))
                                    (congr
                                      (congrArg HAdd.hAdd
                                        (Eq.trans
                                          (Hom.apply_sub (single (fun i => Y) i)
                                            (Hom.apply A (Hom.apply (single (fun x => X) a) x))
                                            (r k • Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))
                                          (congrArg
                                            (HSub.hSub
                                              (Hom.apply (single (fun i => Y) i)
                                                (Hom.apply A (Hom.apply (single (fun x => X) a) x))))
                                            (map_smul (r k) (single (fun i => Y) i)
                                              (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x))))))
                                      (map_smul (r i) (single (fun i => Y) i)
                                        (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))))))
                              (Eq.trans
                                (congrArg (Hom.apply (Hom.pi fun x => v))
                                  (El.snd_pair
                                    (Hom.apply (single (fun x => pow X I) i)
                                      (Hom.apply (single (fun x => X) k) x))
                                    0))
                                (Hom.apply_zero (Hom.pi fun x => v))))
                            (add_zero
                              (Hom.apply (single (fun i => Y) i)
                                    (Hom.apply A (Hom.apply (single (fun x => X) a) x)) -
                                  r k •
                                    Hom.apply (single (fun i => Y) i)
                                      (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)) +
                                r i •
                                  Hom.apply (single (fun i => Y) i)
                                    (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))))))
                      (Hom.apply_add π
                        (Hom.apply (single (fun i => Y) i)
                            (Hom.apply A (Hom.apply (single (fun x => X) a) x)) -
                          r k •
                            Hom.apply (single (fun i => Y) i)
                              (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))
                        (r i •
                          Hom.apply (single (fun i => Y) i)
                            (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))))
                    (congr
                      (congrArg HAdd.hAdd
                        (Eq.trans
                          (Hom.apply_sub π
                            (Hom.apply (single (fun i => Y) i)
                              (Hom.apply A (Hom.apply (single (fun x => X) a) x)))
                            (r k •
                              Hom.apply (single (fun i => Y) i)
                                (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x))))
                          (congrArg
                            (HSub.hSub
                              (Hom.apply π
                                (Hom.apply (single (fun i => Y) i)
                                  (Hom.apply A (Hom.apply (single (fun x => X) a) x)))))
                            (map_smul (r k) π
                              (Hom.apply (single (fun i => Y) i)
                                (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))))))
                      (map_smul (r i) π
                        (Hom.apply (single (fun i => Y) i)
                          (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)))))))
                0)
              (kill
                (El.pair (Hom.apply (single (fun x => pow X I) i) (Hom.apply (single (fun x => X) k) x)) 0)))
  have Q (k) : (∑ₑ i, f i (τ k)) = 0 := by
    unfold f
    rw [← Hom.apply_sum (hx := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J_1) (legal_auto Y J_1)) (legal_auto (pi fun j => Y) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
                                    (Hom.legal_single J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J r x a => legal_auto Y J)) a)) (legal_auto (Hom.apply A (Hom.apply (single (fun x => X)
      (τ k)) x)) J_1)) π, El.sum_single (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hx := by exact fun I_1 => plot_fun fun J_1 r x_1 a => legal_auto (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)) J_1)]
    have h := kill (El.pair 0 (single (fun _ => X) k x))
    simp (disch := first | exact fun I_1 => plot_fun fun J r x a => legal_auto _ J | assumption) [C₀,cols] at h
    refine (congrArg (fun z : (Y.pow I).El ⊤ => π z) ?_).trans h
    ext
    exact of_eq_true
            (Eq.trans
              (congr
                (congrArg Eq
                  (El.eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto Y J)
                    (id fun I_1 =>
                      plot_fun fun J_1 r x_1 a =>
                        legal_auto (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x)) J_1)))
                (Eq.trans
                  (Hom.eval_pi (id fun I_1 => plot_fun fun J r x a => legal_auto Y J)
                    (id fun I_1 => plot_fun fun J r x a => legal_auto v J))
                  ((fun x i => hv x i) x k)))
              (eq_self (Hom.apply A (Hom.apply (single (fun x => X) (τ k)) x))))
  simpa using vanishing r hr τ a cover f P Q i j

variable {K : NSA.Obj.{0}} [G.Small K]

lemma row_cost [Flat Y]
    (A : X.pow K ⟶ₕ Y.pow J) (u v : X.pow K ⟶ₕ Y.pow I)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ i k, u.entry i k = A.entry a k - r i • A.entry (τ i) k)
    (hv : ∀ i k, v.entry i k = A.entry (τ i) k)
    (lr : Legal r) :
    G.res (hcard I) * A.rank ≤ (rows (fun i => u + r i • v) v).rank := by
  refine row_recovery (lr := by exact fun I => lr I) A u v r hr τ a cover ?_ ?_
  · intro x i
    have h : (Hom.eval _ i).comp u =
        (Hom.eval _ a).comp A - r i • (Hom.eval _ (τ i)).comp A := by
      refine Hom.pi_left_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (fun k => ?_)
      ext y
      simpa [Hom.entry_apply] using Hom.congr (hu i k) y
    simpa using Hom.congr h x
  · intro x i
    rw [Hom.eval_eq (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J),Hom.eval_eq (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J)
      (hB := by exact fun I => plot_fun fun J_1 r x a => legal_auto Y J_1) A]
    simp [hv]

lemma col_cost [Flat Y]
    (A : X.pow J ⟶ₕ Y.pow K) (u v : X.pow I ⟶ₕ Y.pow K)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ i k, u.entry k i = A.entry k a - r i • A.entry k (τ i))
    (hv : ∀ i k, v.entry k i = A.entry k (τ i))
    (lr : Legal r) :
    G.res (hcard I) * A.rank ≤ (cols (fun i => u + r i • v) v).rank := by
  refine col_recovery (lr := by exact fun I => lr I) A u v r hr τ a cover ?_ ?_
  · intro x i
    ext k
    simpa [Hom.entry_apply] using Hom.congr (hu i k) x
  · intro x i
    ext k
    simpa [Hom.entry_apply] using Hom.congr (hv i k) x

end Dense
end OAI.NumberTheory.RankCircuits.HX
