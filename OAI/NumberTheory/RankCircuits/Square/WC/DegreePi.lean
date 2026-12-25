-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole
public import OAI.NumberTheory.RankCircuits.Square.WC.Pi
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {I : NSA.Obj.{0}} [G.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, W.Bundle (A i) (A' i)} {β : ∀ i, W.Bundle (B i) (B' i)}

open IPred

open Classical in
private theorem join_plus (V : I → X.Sub) (s : IPred I) (i : I)
    (hV : Legal V) :
    (⋁ₕ j, if j ∈ plus i s then V j else ⊥) =
      V i ⊔ (⋁ₕ j, if j ∈ s then V j else ⊥) := by
  apply eq_of_forall_ge_iff
  intro T
  rename_i p4_1
  refine of_eq_true (?_ : ((Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) ≤ T ↔ (V i ⊔ Sub.join fun (j : NSA.Obj.El I) => if j ∈ s then V j else ⊥) ≤ T) = True)
  refine Eq.trans (?_ : ((Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) ≤ T ↔ (V i ⊔ Sub.join fun (j : NSA.Obj.El I) => if j ∈ s then V j else ⊥) ≤ T) = ((V i ≤ T ∧ ∀ x ∈ s, V x ≤ T) ↔ V i ≤ T ∧ ∀ x ∈ s, V x ≤ T))
    (?_ : ((V i ≤ T ∧ ∀ x ∈ s, V x ≤ T) ↔ V i ≤ T ∧ ∀ x ∈ s, V x ≤ T) = True)
  refine congr (?_ : Iff ((Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) ≤ T) = Iff (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T)) (?_ : ((V i ⊔ Sub.join fun (j : NSA.Obj.El I) =>
    if j ∈ s then V j else ⊥) ≤ T) = (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T))
  refine congrArg Iff (?_ : ((Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) ≤ T) = (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T))
  refine Eq.trans (?_ : ((Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) ≤ T) = ∀ (i_1 : NSA.Obj.El I), (if i_1 = i ∨ i_1 ∈ s then V i_1 else ⊥) ≤ T)
    (?_ : (∀ (a : NSA.Obj.El I), (if a = i ∨ a ∈ s then V a else ⊥) ≤ T) = (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T))
  refine Eq.trans (?_ : ((Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) ≤ T) = ((Sub.join fun (j : NSA.Obj.El I) => if j = i ∨ j ∈ s then V j else ⊥) ≤ T)) (?_ : ((Sub.join fun (i_1 : NSA.Obj.El I) =>
    if i_1 = i ∨ i_1 ∈ s then V i_1 else ⊥) ≤ T) = ∀ (i_1 : NSA.Obj.El I), (if i_1 = i ∨ i_1 ∈ s then V i_1 else ⊥) ≤ T)
  refine congrFun' (?_ : LE.le (Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) = LE.le (Sub.join fun (j : NSA.Obj.El I) => if j = i ∨ j ∈ s then V j else ⊥)) T
  refine congrArg LE.le (?_ : (Sub.join fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) = Sub.join fun (j : NSA.Obj.El I) => if j = i ∨ j ∈ s then V j else ⊥)
  refine Sub.join.congr_simp (fun (j : NSA.Obj.El I) => if j ∈ plus i s then V j else ⊥) (fun (j : NSA.Obj.El I) => if j = i ∨ j ∈ s then V j else ⊥) (?_ : (fun (x : NSA.Obj.El I) => if x ∈ plus i s then V x else ⊥) = fun
    (x : NSA.Obj.El I) => if x = i ∨ x ∈ s then V x else ⊥)
  refine funext (?_ : ∀ (j : NSA.Obj.El I), (if j ∈ plus i s then V j else ⊥) = if j = i ∨ j ∈ s then V j else ⊥)
  intro j
  refine ite_congr (?_ : (j ∈ plus i s) = (j = i ∨ j ∈ s)) (?_ : j = i ∨ j ∈ s → V j = V j) (?_ : ¬(j = i ∨ j ∈ s) → ⊥ = ⊥)
  exact propext mem_plus
  exact fun a => Eq.refl (V j)
  exact fun a => Eq.refl ⊥
  exact propext (Sub.join_le_iff (id fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (legal_or J) (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J) :) a :) (legal_auto i J) :) :) (Plot.app (legal_truth J)
    (Plot.app (legal_ieval_const s J) a :) :) :) (Plot.app (hV J) a :) (legal_auto ⊥ J)))
  refine Eq.trans (?_ : (∀ (a : NSA.Obj.El I), (if a = i ∨ a ∈ s then V a else ⊥) ≤ T) = ((∀ (x : NSA.Obj.El I), x = i → V x ≤ T) ∧ ∀ x ∈ s, V x ≤ T))
    (?_ : ((∀ (x : NSA.Obj.El I), x = i → V x ≤ T) ∧ ∀ x ∈ s, V x ≤ T) = (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T))
  refine Eq.trans (?_ : (∀ (a : NSA.Obj.El I), (if a = i ∨ a ∈ s then V a else ⊥) ≤ T) = ∀ (a : NSA.Obj.El I), (a = i → V a ≤ T) ∧ (a ∈ s → V a ≤ T))
    (?_ : (∀ (x : NSA.Obj.El I), (x = i → V x ≤ T) ∧ (x ∈ s → V x ≤ T)) = ((∀ (x : NSA.Obj.El I), x = i → V x ≤ T) ∧ ∀ x ∈ s, V x ≤ T))
  refine forall_congr (?_ : ∀ (i_1 : NSA.Obj.El I), ((if i_1 = i ∨ i_1 ∈ s then V i_1 else ⊥) ≤ T) = ((i_1 = i → V i_1 ≤ T) ∧ (i_1 ∈ s → V i_1 ≤ T)))
  intro i_1
  refine Eq.trans (?_ : ((if i_1 = i ∨ i_1 ∈ s then V i_1 else ⊥) ≤ T) = if i_1 = i ∨ i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) (?_ : (if i_1 = i ∨ i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) = ((i_1 = i → V i_1 ≤ T) ∧ (i_1 ∈ s → V i_1 ≤ T)))
  exact apply_ite (fun x => x ≤ T) (i_1 = i ∨ i_1 ∈ s) (V i_1) ⊥
  refine Eq.trans (?_ : (if i_1 = i ∨ i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) = (i_1 = i ∨ i_1 ∈ s → V i_1 ≤ T)) (?_ : (i_1 = i ∨ i_1 ∈ s → V i_1 ≤ T) = ((i_1 = i → V i_1 ≤ T) ∧ (i_1 ∈ s → V i_1 ≤ T)))
  refine Eq.trans (?_ : (if i_1 = i ∨ i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) = if i_1 = i ∨ i_1 ∈ s then V i_1 ≤ T else True) (?_ : (if i_1 = i ∨ i_1 ∈ s then V i_1 ≤ T else True) = (i_1 = i ∨ i_1 ∈ s → V i_1 ≤ T))
  refine ite_congr (?_ : (i_1 = i ∨ i_1 ∈ s) = (i_1 = i ∨ i_1 ∈ s)) (?_ : i_1 = i ∨ i_1 ∈ s → (V i_1 ≤ T) = (V i_1 ≤ T)) (?_ : ¬(i_1 = i ∨ i_1 ∈ s) → (⊥ ≤ T) = True)
  exact Eq.refl (i_1 = i ∨ i_1 ∈ s)
  exact fun a => Eq.refl (V i_1 ≤ T)
  intro p4x
  exact eq_true bot_le
  exact propext if_true_right
  exact propext or_imp
  exact propext forall_and
  refine congrFun' (?_ : And (∀ (x : NSA.Obj.El I), x = i → V x ≤ T) = And (V i ≤ T)) (∀ x ∈ s, V x ≤ T)
  refine congrArg And (?_ : (∀ (a : NSA.Obj.El I), a = i → V a ≤ T) = (V i ≤ T))
  exact propext forall_eq
  refine Eq.trans (?_ : ((V i ⊔ Sub.join fun (j : NSA.Obj.El I) => if j ∈ s then V j else ⊥) ≤ T) = (V i ≤ T ∧ (Sub.join fun (j : NSA.Obj.El I) => if j ∈ s then V j else ⊥) ≤ T)) (?_ : (V i ≤ T ∧ (Sub.join fun (j : NSA.Obj.El I) =>
    if j ∈ s then V j else ⊥) ≤ T) = (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T))
  exact propext sup_le_iff
  refine congrArg (And (V i ≤ T)) (?_ : ((Sub.join fun (i : NSA.Obj.El I) => if i ∈ s then V i else ⊥) ≤ T) = ∀ a ∈ s, V a ≤ T)
  refine Eq.trans (?_ : ((Sub.join fun (i : NSA.Obj.El I) => if i ∈ s then V i else ⊥) ≤ T) = ∀ (i : NSA.Obj.El I), (if i ∈ s then V i else ⊥) ≤ T) (?_ : (∀ (a : NSA.Obj.El I), (if a ∈ s then V a else ⊥) ≤ T) = ∀ a ∈ s, V a ≤ T)
  exact propext (Sub.join_le_iff (id fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a :) :) (Plot.app (hV J) a :) (legal_auto ⊥ J)))
  refine forall_congr (?_ : ∀ (i : NSA.Obj.El I), ((if i ∈ s then V i else ⊥) ≤ T) = (i ∈ s → V i ≤ T))
  intro i_1
  refine Eq.trans (?_ : ((if i_1 ∈ s then V i_1 else ⊥) ≤ T) = if i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) (?_ : (if i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) = (i_1 ∈ s → V i_1 ≤ T))
  exact apply_ite (fun x => x ≤ T) (i_1 ∈ s) (V i_1) ⊥
  refine Eq.trans (?_ : (if i_1 ∈ s then V i_1 ≤ T else ⊥ ≤ T) = if i_1 ∈ s then V i_1 ≤ T else True) (?_ : (if i_1 ∈ s then V i_1 ≤ T else True) = (i_1 ∈ s → V i_1 ≤ T))
  refine ite_congr (?_ : (i_1 ∈ s) = (i_1 ∈ s)) (?_ : i_1 ∈ s → (V i_1 ≤ T) = (V i_1 ≤ T)) (?_ : i_1 ∉ s → (⊥ ≤ T) = True)
  exact Eq.refl (i_1 ∈ s)
  exact fun a => Eq.refl (V i_1 ≤ T)
  intro p4x
  exact eq_true bot_le
  exact propext if_true_right
  exact iff_self (V i ≤ T ∧ ∀ x ∈ s, V x ≤ T)

variable [C.Compact] [W.Graded]
variable (a α)

theorem d_direct [t.h.Small I] (f : ∀ i, A i ⟶ₕ X)
    (hf : ∀ i, ∃ f' g g', (α i).Arrow a (f i) f' ∧ a.Arrow (α i) g g' ∧
      g.comp (f i) = Hom.id _ ∧ ∀ j, j ≠ i → g.comp (f j) = 0)
    (U : ∀ i, (A i).Sub) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α)
    (lf : Legal f) (hU : Legal U) :
    a.d (⋁ₕ i, (f i).image (U i)) k =ₐ[t.h.v] Scale.sum (fun i => (α i).d (U i) k) := by
  classical
  have : Legal X' := a.legal_hot
  let P (s : IPred I) := ⋁ₕ i, if i ∈ s then (f i).image (U i) else ⊥
  have step (s) (i) (hi : i ∉ s) :
      a.d (P (plus i s)) k =ₐ[t.h.v] a.d (P s) k + (α i).d (U i) k := by
    obtain ⟨f',g,g',hf,hg,h₁,h₂⟩ := hf i
    unfold P
    rw [join_plus (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (legal_auto X J)) (Plot.app (lf J) a)) (Plot.app (hU J) a)) _ s i, add_comm]
    refine hf.d_split hg h₁ _ _ (Sub.join_le (hU := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app
                                                         (hA J) a)) (legal_auto X J)) (Plot.app (lf J) a)) (Plot.app (hU J) a)) (legal_auto ⊥ J)) (fun j => ?_)) k
    split
    · rw [Hom.image_le_iff]
      intro x _
      rw [Hom.mem_ker, ← Hom.comp_apply, h₂ j (by rintro rfl; contradiction)]
      simp
    · exact bot_le
  simpa [P] using ipred_eq_sum_thru (hμ := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d J) (legal_auto X J)) (this J)) (legal_auto a J)) (Plot.app (Plot.app (Plot.app (Plot.app
                                                (Sub.legal_join J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (legal_auto X J)) (plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (legal_truth J_1) (Plot.app (Plot.app (Plot.app
                                                (Plot.app (legal_ieval J_1) (legal_auto I J_1)) (legal_auto (fixed Prop) J_1)) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a)) (Plot.app (Plot.app
                                                (Plot.app (Plot.app (Hom.legal_image J_1) (Plot.app (hA J_1) a)) (legal_auto X J_1)) (Plot.app (lf J_1) a)) (Plot.app (hU J_1) a)) (legal_auto ⊥ J_1)))) (legal_auto k J))
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hα J) a)) (Plot.app (hU J) a)) (legal_auto k J)) t.gaps.2.2.le
    (fun s => a.d (P s) k) _ step

variable [W.HasPi] [t.r.Small I]

theorem d_pi (U : ∀ i, (A i).Sub) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) (hU : Legal U) :
    (pi α hA hA' hα).d (Sub.pi U) k =ₐ[t.h.v] Scale.sum (fun i => (α i).d (U i) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  rw [Sub.pi_eq_join (hA := by exact fun I => hA I) (hU := by exact fun I => hU I)]
  refine (pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α).d_direct (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I)
    (lf := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Hom.legal_single I_1) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (hA I_1)) (hU := by exact fun I => hU I) α (Hom.single A) (fun i => ⟨_,_,_,
    arrow_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i, arrow_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i, ?_,?_⟩) U k
  · ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval A i) (Hom.single A i) p4_6) (Hom.eval_single_self (id fun I => hA I)))) (Hom.id_apply p4_6))
    (eq_self p4_6)))
  · intro j hj
    ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval A i) (Hom.single A j) p4_6) (Hom.eval_single_of_ne (Ne.symm hj) (id fun I => hA I))))
      (Hom.zero_apply p4_6)) (eq_self 0)))

theorem vol_pi (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (pi α hA hA' hα).vol k =ₐ[t.h.v] Scale.sum (fun i => (α i).vol k) := by
  exact Eq.mp
          (congrFun'
            (congrArg (AlmostEq (Scale.v t.h))
              (congrArg Scale.R.val
                (congrFun'
                  (congrArg
                    (@d G κC C κH H t W (Obj.pi fun i => A i) (fun p => Obj.pi fun i => A' i p)
                      (pi α (fun I => hA I) (fun I => hA' I) fun I => hα I))
                    (Sub.pi_top (id fun I => hA I)))
                  k)))
            ↑(Scale.sum fun i => vol (α i) k))
          (d_pi α (fun x => ⊤) k (fun I => hA I) (fun I => hA' I) (fun I => hα I) fun I_1 =>
            plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hA J) a))

omit [C.Compact] in
private theorem graph_block_join (f : ∀ i, A i ⟶ₕ B i)
    (hA : Legal A) (hB : Legal B) (hf : Legal f) :
    (Hom.block f).graph =
      ⋁ₕ i, ((Hom.single A i).prod (Hom.single B i)).image (f i).graph := by
  rw [← Hom.graphOver_top, ← Sub.pi_top (hA := by exact fun I => hA I) (A:=A), Sub.pi_eq_join (hA := by exact fun I => hA I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hA J) a)),
    Hom.graphOver_eq_image, Hom.image_join (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J)) (Plot.app (Plot.app
                                                       (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Sub.legal_top J) (Plot.app (hA J) a))) _]
  congr 1
  funext i
  rw [← Hom.graphOver_top, Hom.graphOver_eq_image,
    ← Hom.image_comp, ← Hom.image_comp]
  congr 1
  ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.pair (Hom.id (Obj.pi fun i => A i)) (Hom.block f)) (Hom.single A i) p4_2) (Eq.trans (Hom.pair_apply (Hom.id (Obj.pi fun i => A i))
    (Hom.block f) (Hom.apply (Hom.single A i) p4_2)) (congr (congrArg El.pair (Hom.id_apply (Hom.apply (Hom.single A i) p4_2))) (Hom.block_single (id fun I => hA I) (id fun I => hB I) (id fun I => hf I)))))) (Eq.trans (Hom.comp_apply
    (Hom.prod (Hom.single A i) (Hom.single B i)) (Hom.pair (Hom.id (A i)) (f i)) p4_2) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.prod (Hom.single A i) (Hom.single B i))) (Eq.trans (Hom.pair_apply (Hom.id (A i)) (f i) p4_2) (congrFun'
    (congrArg El.pair (Hom.id_apply p4_2)) (Hom.apply (f i) p4_2)))) (Hom.prod_apply (Hom.single A i) (Hom.single B i) (El.pair p4_2 (Hom.apply (f i) p4_2)))) (congr (congrArg El.pair (congrArg (Hom.apply (Hom.single A i)) (El.fst_pair p4_2
    (Hom.apply (f i) p4_2)))) (congrArg (Hom.apply (Hom.single B i)) (El.snd_pair p4_2 (Hom.apply (f i) p4_2))))))) (eq_self (El.pair (Hom.apply (Hom.single A i) p4_2) (Hom.apply (Hom.single B i) (Hom.apply (f i) p4_2))))))

variable (β)

theorem pole_block (f : ∀ i, A i ⟶ₕ B i) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α)
    (hB : Legal B) (hB' : Legal B')
    (hβ : Legal β)
    (hf : Legal f) :
    (pi α hA hA' hα).pole (pi β hB hB' hβ) (Hom.block f) k
      =ₐ[t.h.v] Scale.sum (fun i => (α i).pole (β i) (f i) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  unfold pole
  rw [graph_block_join f hA hB hf,
    Scale.sum_sub (f:=fun i => (α i).vol k) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_vol J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hα J) a)) (legal_auto k J))
      (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hA J) a)) (Plot.app (hB J) a))) (plot_fun fun J_1 r x_1 a_1 => Plot.app
            (Plot.app (Obj.legal_prod J_1) (Plot.app (Plot.app (hA' J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (hB' J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
            (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hA' J) a)) (Plot.app (hB' J) a)) (Plot.app
            (hα J) a)) (Plot.app (hβ J) a))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hf J) a))) (legal_auto k J))]
  have h := (pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α ×ᵥ pi (hA := by exact fun I => hB I) (hA' := by exact fun I => hB' I) (hα := by exact fun I => hβ I) β).d_direct
    (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hA J) a)) (Plot.app (hB J) a))
    (hA' := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Obj.legal_prod J_1) (Plot.app (Plot.app (hA' J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                 (plot_id J_1)))) a_1)) (Plot.app (Plot.app (hB' J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))
    (hα := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hA' J) a)) (Plot.app (hB' J) a)) (Plot.app (hα J) a))
                (Plot.app (hβ J) a)) (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun j => A j) J)) (Plot.app
                                                 (hB J) a)) (legal_auto (Obj.pi fun i => B i) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app
    (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hB J)) a))
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_graph J) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hf J) a)) (fun i => α i ×ᵥ β i)
    (fun i => (Hom.single A i).prod (Hom.single B i))
    (fun i => ⟨_,_,_,(arrow_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i).prod (arrow_single (hA := by exact fun I => hB I) (hA' := by exact fun I => hB' I)
      (hα := by exact fun I => hβ I) β i),
      (arrow_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i).prod (arrow_eval (hA := by exact fun I => hB I) (hA' := by exact fun I => hB' I) (hα := by exact fun I => hβ I) β i),
      by (ext; exacts [(by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (congr (congrArg Eq (congrArg El.fst (Eq.trans (Hom.comp_apply (Hom.prod (Hom.eval A i) (Hom.eval B i)) (Hom.prod (Hom.single A i)
            (Hom.single B i)) p4_6) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.prod (Hom.eval A i) (Hom.eval B i))) (Hom.prod_apply (Hom.single A i) (Hom.single B i) p4_6)) (Hom.prod_apply (Hom.eval A i) (Hom.eval B i) (El.pair
            (Hom.apply (Hom.single A i) (El.fst p4_6)) (Hom.apply (Hom.single B i) (El.snd p4_6))))) (Eq.trans (congr (congrArg El.pair (Eq.trans (congrArg (Hom.apply (Hom.eval A i)) (El.fst_pair (Hom.apply (Hom.single A i) (El.fst p4_6))
            (Hom.apply (Hom.single B i) (El.snd p4_6)))) (Hom.eval_single_self (id fun I => hA I)))) (Eq.trans (congrArg (Hom.apply (Hom.eval B i)) (El.snd_pair (Hom.apply (Hom.single A i) (El.fst p4_6)) (Hom.apply (Hom.single B i)
            (El.snd p4_6)))) (Hom.eval_single_self (id fun I => hB I)))) (El.eta p4_6)))))) (congrArg El.fst (Hom.id_apply p4_6))) (eq_self (El.fst p4_6)))), (by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (congr
            (congrArg Eq (congrArg El.snd (Eq.trans (Hom.comp_apply (Hom.prod (Hom.eval A i) (Hom.eval B i)) (Hom.prod (Hom.single A i) (Hom.single B i)) p4_6) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.prod (Hom.eval A i)
            (Hom.eval B i))) (Hom.prod_apply (Hom.single A i) (Hom.single B i) p4_6)) (Hom.prod_apply (Hom.eval A i) (Hom.eval B i) (El.pair (Hom.apply (Hom.single A i) (El.fst p4_6)) (Hom.apply (Hom.single B i) (El.snd p4_6))))) (Eq.trans
            (congr (congrArg El.pair (Eq.trans (congrArg (Hom.apply (Hom.eval A i)) (El.fst_pair (Hom.apply (Hom.single A i) (El.fst p4_6)) (Hom.apply (Hom.single B i) (El.snd p4_6)))) (Hom.eval_single_self (id fun I => hA I)))) (Eq.trans
            (congrArg (Hom.apply (Hom.eval B i)) (El.snd_pair (Hom.apply (Hom.single A i) (El.fst p4_6)) (Hom.apply (Hom.single B i) (El.snd p4_6)))) (Hom.eval_single_self (id fun I => hB I)))) (El.eta p4_6)))))) (congrArg El.snd
            (Hom.id_apply p4_6))) (eq_self (El.snd p4_6))))]), fun j hj => by
        (ext; exacts [(by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (congrArg El.fst (Eq.trans (Hom.comp_apply (Hom.prod (Hom.eval A i) (Hom.eval B i)) (Hom.prod (Hom.single A j)
           (Hom.single B j)) p4_6) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.prod (Hom.eval A i) (Hom.eval B i))) (Hom.prod_apply (Hom.single A j) (Hom.single B j) p4_6)) (Hom.prod_apply (Hom.eval A i) (Hom.eval B i) (El.pair (Hom.apply
           (Hom.single A j) (El.fst p4_6)) (Hom.apply (Hom.single B j) (El.snd p4_6))))) (Eq.trans (congr (congrArg El.pair (Eq.trans (congrArg (Hom.apply (Hom.eval A i)) (El.fst_pair (Hom.apply (Hom.single A j) (El.fst p4_6)) (Hom.apply
           (Hom.single B j) (El.snd p4_6)))) (Hom.eval_single_of_ne (Ne.symm hj) (id fun I => hA I)))) (Eq.trans (congrArg (Hom.apply (Hom.eval B i)) (El.snd_pair (Hom.apply (Hom.single A j) (El.fst p4_6)) (Hom.apply (Hom.single B j)
           (El.snd p4_6)))) (Hom.eval_single_of_ne (Ne.symm hj) (id fun I => hB I)))) El.pair_zero)))) El.fst_zero)) (Eq.trans (congrArg El.fst (Hom.zero_apply p4_6)) El.fst_zero))
           (eq_self 0))), (by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (congrArg El.snd (Eq.trans (Hom.comp_apply (Hom.prod (Hom.eval A i) (Hom.eval B i)) (Hom.prod (Hom.single A j)
           (Hom.single B j)) p4_6) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.prod (Hom.eval A i) (Hom.eval B i))) (Hom.prod_apply (Hom.single A j) (Hom.single B j) p4_6)) (Hom.prod_apply (Hom.eval A i) (Hom.eval B i) (El.pair (Hom.apply
           (Hom.single A j) (El.fst p4_6)) (Hom.apply (Hom.single B j) (El.snd p4_6))))) (Eq.trans (congr (congrArg El.pair (Eq.trans (congrArg (Hom.apply (Hom.eval A i)) (El.fst_pair (Hom.apply (Hom.single A j) (El.fst p4_6)) (Hom.apply
           (Hom.single B j) (El.snd p4_6)))) (Hom.eval_single_of_ne (Ne.symm hj) (id fun I => hA I)))) (Eq.trans (congrArg (Hom.apply (Hom.eval B i)) (El.snd_pair (Hom.apply (Hom.single A j) (El.fst p4_6)) (Hom.apply (Hom.single B j)
           (El.snd p4_6)))) (Hom.eval_single_of_ne (Ne.symm hj) (id fun I => hB I)))) El.pair_zero)))) El.snd_zero)) (Eq.trans (congrArg El.snd (Hom.zero_apply p4_6)) El.snd_zero)) (eq_self 0)))])⟩)
    (fun i => (f i).graph) k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := Sub.join fun i => Hom.image (Hom.prod (Hom.single A i) (Hom.single B i)) (f i).graph
   let q3 := d (prod (pi α hA hA' hα) (pi β hB hB' hβ)) q2 k
   let q4 := Scale.R.val (vol (pi α hA hA' hα) k - q3)
   let q5 := Scale.sum fun i => d (prod (α i) (β i)) (f i).graph k
   let q6 := Scale.R.val ((Scale.sum fun i => vol (α i) k) - q5)
   have q10 := @vol_pi _ _ _ _ _ _ _ _ qi1 _ _ _ qi2 qi3 _ qi5 k (fun (q7 : Probe) => hA q7) (fun (q8 : Probe) => hA' q8) (fun (q9 : Probe) => hα q9)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q15 := fun (q14 : Probe) => hA q14
   have q17 := fun (q16 : Probe) => hA' q16
   have q19 := fun (q18 : Probe) => hα q18
   let q20 := Scale.R.val (Scale.sum fun i => vol (α i) k)
   let q21 := Scale.R.val (vol (pi α q15 q17 q19) k) - q20
   have q22 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v t.h) q13 q21) (@Iff.refl _) q10
   let q24 := Tropic.Step.two q12
   let q25 := q4 - q6
   let q26 := Scale.R.val (vol (pi α hA hA' hα) k)
   let q27 := Scale.R.val q3
   let q28 := Scale.R.val q5
   have q30 := fun (q29 : Probe) => hB q29
   have q32 := fun (q31 : Probe) => hB' q31
   have q34 := fun (q33 : Probe) => hβ q33
   let q35 := Scale.R.val (d (prod (pi α q15 q17 q19) (pi β q30 q32 q34)) q2 k) - q28
   let q36 : (Tropic.Basis q12) := { base := 19, env := Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q21) fun h => q13) (Tropic.fork q12 2 (fun h => q25) (Tropic.fork q12 3 (fun h => q26 - q27) fun h => q27)))
                                       (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => q26) fun h => q20 - q28) (Tropic.fork q12 7 (fun h => q28) (Tropic.fork q12 8 (fun h => q20) fun h => q35))) }
   have q37 := Tropic.spot_intro q12 q36 3 (q26 - q27) 19 rfl rfl
   have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro q12 q36 4 q27 19 rfl rfl) _ _ (Tropic.spot_intro q12 q36 5 q26 19 rfl rfl) (Tropic.Op.subRow q12 q26 q27)
   have q39 := Tropic.spot_intro q12 q36 6 (q20 - q28) 19 rfl rfl
   have q40 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro q12 q36 7 q28 19 rfl rfl) _ _ (Tropic.spot_intro q12 q36 8 q20 19 rfl rfl) (Tropic.Op.subRow q12 q20 q28)
   have q41 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzNeg _ _ _ q40)
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q36 9 q35 19 rfl rfl) _ _ (Tropic.spot_intro q12 q36 7 q28 19 rfl rfl) _ _ (Tropic.spot_intro q12 q36 4 q27 19 rfl rfl) (Tropic.Op.subRow q12 q27 q28)
   have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q12 q36 _ (@Tropic.Lin.radd q12 q36 q21 _ (@Tropic.spot_intro q12 q36 0 q21 19 rfl rfl) q20 _ (Tropic.spot_intro q12 q36 8 q20 19 rfl rfl) q26 _
     (Tropic.spot_intro q12 q36 5 q26 19 rfl rfl) (@Tropic.Op.subRow q12 q26 q20)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q36 q25 _ (@Tropic.spot_intro q12 q36 2 q25 19 rfl rfl) _ _ q39 _ _ q37 (@Tropic.Op.subRow q12 _ _)) _ q43
   have q45 := Tropic.Lin.ofZero _ _ false q25 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v t.h) q13 q35) (@Iff.refl _) h
   have q53 := Tropic.checked q12 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q63 := fun (q1 : ¬AlmostEq (Scale.v t.h) q4 q6) => have q48 := (fun (q47 : ¬Tropic.Cmp q12 (Scale.v t.h) q13 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48)
     (Tropic.Step.cmp_z _ _ _ _ q22) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 1 q13 19 rfl rfl) _ _ (Tropic.spot_intro q12 q36 2 q25 19 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q22)
     (Tropic.Mag.rootMark q12 (Scale.v t.h)) :); have q55 := (fun (q46 : Tropic.Cmp q12 q24 q25 q35) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q36 2 q25 19 rfl rfl) _ _
     (Tropic.spot_intro q12 q36 9 q35 19 rfl rfl) q46 q49 (Tropic.Mag.twoMark q12 (Scale.v t.h)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q36 9 q35 19 rfl rfl) _ _
     (Tropic.spot_intro q12 q36 1 q13 19 rfl rfl) q50 (Tropic.Step.cmp_link _ _ _ _ q46 q49) _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) q53 :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall q12 q36 false q25 true q35
     (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q12 q36 9 q35 19 rfl rfl) q55 :); have q60 := (fun (q23 : ¬Tropic.Cmp q12 q24 q25 q21) => have q57 := (Tropic.Lin.ofSmall q12 q36 false q25 false q21 (Tropic.Pack.spot
     (Nat.pow 19 0)) (Tropic.spot_intro q12 q36 0 q21 19 rfl rfl) q23 :); have q58 := (Tropic.Lin.plus q12 q36 false q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q56 (Tropic.Pack.spot (Nat.pow 19 0)) q57 :);
     (Tropic.Lin.finish q12 q36 false q25 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q12 _ 2 q25 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0))))
     (Tropic.Lin.plus _ _ _ _ _ q45 _ q58) 0 (@Tropic.checked q12 q36 _ 19 rfl rfl) q49 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q49 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q22 q61 _ (@Tropic.Mag.plus q12 q36 _ _ q51 _ (@Tropic.Mag.weak q12 q36 _ q24 q25 _ (Tropic.spot_intro q12 q36 2 q25 19 rfl rfl) q21 _
     (Tropic.spot_intro q12 q36 0 q21 19 rfl rfl) (Classical.byContradiction q60) q49 (Tropic.Mag.twoMark q12 (Scale.v t.h)))) (@Tropic.checked q12 q36 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
   exact Classical.byContradiction q63)

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
