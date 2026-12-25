-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Pi
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

/-!
# Codiagonal and wire sums
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}}

namespace Zone

/-- Product of copies of a zone folds down into the zone.
Indeed, for a partial sum wire map, its image together with
the zone does not grow when adding an index. Use the dimension
as a potential for telescoping. -/
theorem image_codiag_le (I : NSA.Obj.{0}) [G.Small I] (U : C.Zone A) :
    (pi (fun _ : I => U)).image (Knobs.codiag I A) ≤ U := by
  have := G.small_hFinite I
  let P := pi (fun _ : I => U)
  let Z (p : IPred I) := U ⊔ P.image (Knobs.subtotal A p)
  have step (p : IPred I) (i : I) (hi : i ∉ p) : Z (IPred.plus i p) ≤ Z p := by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi, act_add_map, Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot : Z IPred.emptyP ≤ U := by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp
  have eq : U = Z IPred.fullP := by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (ipred_telescope (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_dim J) (legal_auto A J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.prod A A) J)) (legal_auto A J))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (legal_auto A J)) (legal_auto A J)) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.pi fun x => A) J)) (legal_auto A J))
      (legal_auto P J)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_subtotal J) (legal_auto I J)) (plot_proof fun i => kx.arity)) (legal_auto A J)) a)))) (legal_auto (Knobs.add A) J))) (fun p => (Z p).dim)
      (fun p i hi => dim_mono (step p i hi))).trans (dim_mono bot)
  exact le_trans (b := Z IPred.fullP) le_sup_right eq.ge

end Zone

def Pin.sum [s.q.Small I] (x : I → C.Pin s A) : C.Pin s A :=
  C.act (Knobs.codiag I A) (Pin.pi x)

scoped notation3 "∑ₚ " (...) ", " r:67:(scoped f => Pin.sum f) => r


namespace Pin

theorem legal_sum : Legal (@sum G kx C s) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → kx.Wire), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Obj), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Scale.Small s.q (x_1 i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x_1 i) → C.Pin s
    (x i)), Plot x_3 → Plot fun i => sum (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun J A hA I hI m _hm x hx => (?_ : Plot fun i => sum (x i))
  have : ∀ j, G.Small (I j) := fun j => s.small _
  unfold sum; exact Plot.app (Plot.app (Plot.app (Plot.app (C.legal_act s J) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) hI) (plot_proof fun i => kx.arity)) (plot_fun fun J_1 r x a => Plot.app (Plot.asLegal hA J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))) hA) (Plot.app (Plot.app (Plot.app (Knobs.legal_codiag J) hI) (plot_proof fun i => kx.arity)) hA)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi J) hI) (plot_fun fun J_1 r x a => Plot.app
    (Plot.asLegal hA J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => m i)) hx)

variable [s.q.Small I] {x y : I → C.Pin s A}

theorem sum_congr (h : ∀ i, x i = y i) : (∑ₚ i, x i) = ∑ₚ i, y i :=
  congrArg sum (funext h)

@[simp] theorem sum_zero : (∑ₚ _ : I, (0 : C.Pin s A)) = 0 := by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans
                  (congrArg (C.act (Knobs.codiag I A))
                    (pi_zero (id fun I_1 => plot_fun fun J r x a => legal_auto A J)))
                  (act_zero (Knobs.codiag I A))))
              0)
            (eq_self 0))

theorem sum_add (hx : Legal x) (hy : Legal y) :
    (∑ₚ i, (x i + y i)) = (∑ₚ i, x i) + ∑ₚ i, y i := by
  unfold sum
  rw [← act_add]
  exact congrArg _ (pi_ext (hW := by exact fun I_1 => plot_fun fun J r x a => legal_auto A J) (by exact of_eq_true (Eq.trans (forall_congr fun i => Eq.trans (congr (congrArg Eq (eval_pi i (id fun I_1 => plot_fun fun J r x a =>
    legal_auto A J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (C.legal_add s J) (legal_auto A J)) (Plot.app (hx J) a)) (Plot.app (hy J) a)))) (Eq.trans (eval_add (pi fun i => x i) (pi fun i => y i) i) (congr
    (congrArg HAdd.hAdd (eval_pi i (id fun I_1 => plot_fun fun J r x a => legal_auto A J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (hx J) a))) (eval_pi i (id fun I_1 => plot_fun fun J r x a => legal_auto A J) (id fun I_1 =>
    plot_fun fun J r x a => Plot.app (hy J) a))))) (eq_self (x i + y i))) (implies_true (NSA.Obj.El I)))))

theorem sum_neg (hx : Legal x) :
    (∑ₚ i, -x i) = -(∑ₚ i, x i) := by
  unfold sum; rw [← act_neg]
  exact congrArg _ (pi_ext (hW := by exact fun I_1 => plot_fun fun J r x a => legal_auto A J) (by exact of_eq_true (Eq.trans (forall_congr fun i => Eq.trans (congr (congrArg Eq (eval_pi i (id fun I_1 => plot_fun fun J r x a =>
    legal_auto A J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_neg J) (legal_auto A J)) (Plot.app (hx J) a)))) (Eq.trans (eval_neg (pi fun i => x i) i) (congrArg Neg.neg (eval_pi i (id fun I_1 => plot_fun
    fun J r x a => legal_auto A J) (id fun I_1 => plot_fun fun J r x_1 a => Plot.app (hx J) a))))) (eq_self (-x i))) (implies_true (NSA.Obj.El I)))))

theorem sum_sub (hx : Legal x) (hy : Legal y) :
    (∑ₚ i, (x i - y i)) = (∑ₚ i, x i) - ∑ₚ i, y i := by
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (Eq.trans
                    (sum.congr_simp (fun i => x i - y i) (fun i => x i + -y i)
                      (funext fun i => sub_eq_add_neg (x i) (y i)))
                    (sum_add (id fun I => hx I)
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app (Plot.app (legal_neg J) (legal_auto A J)) (Plot.app (hy J) a))))
                  (congrArg (HAdd.hAdd (sum fun i => x i)) (sum_neg (id fun I => hy I)))))
              (sub_eq_add_neg (sum fun i => x i) (sum fun i => y i)))
            (eq_self ((sum fun i => x i) + -sum fun i => y i)))

end Pin


theorem Zone.sum_mem [s.q.Small I] {U : C.Zone A} {x : I → C.Pin s A}
    (h : ∀ i, x i ∈ₕ U) (hx : Legal x) :
    (∑ₚ i, x i) ∈ₕ U := by
  have := s.small I
  apply image_codiag_le I U
  apply act_mem_image
  rename_i p4_1
  refine Eq.mpr (?_ : contains (pi fun (x : NSA.Obj.El I) => U) (Pin.pi fun (i : NSA.Obj.El I) => x i) = ∀ (i : NSA.Obj.El I), contains U (x i)) h
  refine id (?_ : contains (pi fun (x : NSA.Obj.El I) => U) (Pin.pi fun (i : NSA.Obj.El I) => x i) = ∀ (a : NSA.Obj.El I), contains U (x a))
  refine Eq.trans (?_ : contains (pi fun (x : NSA.Obj.El I) => U) (Pin.pi fun (i : NSA.Obj.El I) => x i) = ∀ (i : NSA.Obj.El I), contains U (Pin.eval (Pin.pi fun (i : NSA.Obj.El I) => x i) i)) (?_ : (∀ (a : NSA.Obj.El I), contains U
    (Pin.eval (Pin.pi fun (i : NSA.Obj.El I) => x i) a)) = ∀ (a : NSA.Obj.El I), contains U (x a))
  exact propext (mem_pi (id fun I_1 => plot_fun fun J r x a => legal_auto A J) (id fun I_1 => plot_fun fun J r x a => legal_auto U J))
  exact forall_congr fun i => congrArg (contains U) (Pin.eval_pi i (id fun I_1 => plot_fun fun J r x a => legal_auto A J) (id fun I_1 => plot_fun fun J r x_1 a => (Plot.app (hx J) a :)))

end OAI.NumberTheory.RankCircuits.HX
