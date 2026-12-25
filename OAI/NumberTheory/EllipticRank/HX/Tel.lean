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

namespace Hom
open Obj

variable {X Y : C.Obj}

theorem range_bot_iff {f : X ⟶ₕ Y} : f.range = ⊥ ↔ f = 0 := by
  constructor
  · intro h; ext x; simpa only [h, Sub.mem_bot, zero_apply] using f.apply_mem_range x
  · rintro rfl; ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, eq_comm]

theorem rank_eq_zero {f : X ⟶ₕ Y} : f.rank = 0 ↔ f = 0 := by
  rw [rank,Sub.dim_eq_zero,range_bot_iff]

theorem rank_zero : (0 : X ⟶ₕ Y).rank = 0 := rank_eq_zero.2 rfl

variable [G.Small I]

open Classical in
def partSum (f : I → (X ⟶ₕ Y)) (p : IPred I) : X ⟶ₕ Y :=
  ∑ₕ i, if i ∈ p then f i else 0

theorem legal_partSum : Legal (@partSum G kx C) := by unfold partSum; exact fun I => plot_fun (α := fun i => Obj) (β := fun i x => {X Y : HX.Obj C} → [Scale.Small G x] → (NSA.Obj.El x → X ⟶ₕ Y) → NSA.Obj.El (IPred x) → X ⟶ₕ Y)
                                                        fun J r x a => plot_fun (α := fun i => HX.Obj C) (β := fun i x_1 => {Y : HX.Obj C} → [Scale.Small G (x i)] → (NSA.Obj.El (x i) → x_1 ⟶ₕ Y) → NSA.Obj.El (IPred (x i)) → x_1 ⟶ₕ Y)
                                                        fun J_1 r x_1 a => plot_fun (α := fun i => HX.Obj C) (β := fun i x_2 => [Scale.Small G (x (ieval r i))] → (NSA.Obj.El (x (ieval r i)) → x_1 i ⟶ₕ x_2) → NSA.Obj.El (IPred (x
                                                        (ieval r i))) → x_1 i ⟶ₕ x_2) fun J_2 r_1 x_2 a => plot_fun (α := fun i => Scale.Small G (x (ieval r (ieval r_1 i)))) (β := fun i x_3 => (NSA.Obj.El (x (ieval r (ieval r_1 i))) → x_1
                                                        (ieval r_1 i) ⟶ₕ x_2 i) → NSA.Obj.El (IPred (x (ieval r (ieval r_1 i)))) → x_1 (ieval r_1 i) ⟶ₕ x_2 i) fun J_3 r_2 x_3 a => plot_fun (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1
                                                        (ieval r_2 i)))) → x_1 (ieval r_1 (ieval r_2 i)) ⟶ₕ x_2 (ieval r_2 i)) (β := fun i x_4 => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 i))))) → x_1 (ieval r_1
                                                        (ieval r_2 i)) ⟶ₕ x_2 (ieval r_2 i)) fun J_4 r_3 x_4 a => plot_fun (α := fun i => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))))) (β := fun i x => x_1
                                                        (ieval r_1 (ieval r_2 (ieval r_3 i))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 i))) fun J_5 r_4 x_5 a => Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3
                                                        (ieval r_4 i)))))) → x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (β := fun i x => x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                                        (ieval r_4 i)))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (f := fun i => sum) (Plot.app (α := fun i => HX.Obj C) (β := fun i x_6 => (NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2
                                                        (ieval r_3 (ieval r_4 i)))))) → x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))) ⟶ₕ x_6) → x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))) ⟶ₕ x_6) (f := fun i => @sum G kx C
                                                        (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_3 (ieval r_3 (ieval r_4 i))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (α := fun i =>
                                                        HX.Obj C) (β := fun i x_6 => {Y : HX.Obj C} → (NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) → x_6 ⟶ₕ Y) → x_6 ⟶ₕ Y) (f := fun i => @sum G kx C (x (ieval r
                                                        (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_3 (ieval r_3 (ieval r_4 i)))) (Plot.app (α := fun i => Scale.Small G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3
                                                        (ieval r_4 i))))))) (β := fun i x_6 => {X Y : HX.Obj C} → (NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) → X ⟶ₕ Y) → X ⟶ₕ Y) (Plot.app (α := fun i => Obj)
                                                        (β := fun i x => [Scale.Small G x] → {X Y : HX.Obj C} → (NSA.Obj.El x → X ⟶ₕ Y) → X ⟶ₕ Y) (legal_sum J_5) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))
                                                        (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (T := internalSpace Dyn) (f := fun x_6 => x) (Plot.asLegal (α := fun i => Obj) ‹Plot (α := fun i => Obj)
                                                        (S := internalSpace Dyn) x› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_2)
                                                        (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app
                                                        (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4)
                                                        (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (x := fun i => x_3 (ieval r_3 (ieval r_4 i))) (plot_proof (p := fun i => Scale.Small G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3
                                                        (ieval r_4 i))))))) fun i => x_3 (ieval r_3 (ieval r_4 i)))) (x := fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1)
                                                        (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x => x_1) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i =>
                                                        HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x_1› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1)
                                                        (legal_ieval_const r_1 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4)
                                                        (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5)
                                                        (plot_id J_5))))))) (x := fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn)
                                                        (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x => x_2) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn)
                                                        (Space.prod C.zoneSpace C.zoneSpace)) x_2› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i =>
                                                        NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5)
                                                        (plot_id J_5)))))) (x := fun i i_1 => ite (i_1 ∈ x_5 i) (h := Classical.propDecidable (i_1 ∈ x_5 i)) (x_4 (ieval r_4 i) i_1) 0) (plot_fun (α := fun i => NSA.Obj.El (x (ieval r
  (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (β := fun i x => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) fun J_6 r_5 x_6 a => @plot_ite _ (fun i => x_1 (ieval r_1 (ieval r_2
  (ieval r_3 (ieval r_4 (ieval r_5 i))))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) _ _ (fun i => Membership.mem (γ := NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))))) (x_5
  (ieval r_5 i)) (x_6 i)) (fun i => Classical.propDecidable (Membership.mem (γ := NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))))) (x_5 (ieval r_5 i)) (x_6 i))) _ _ (Plot.app (α := fun i =>
  Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J_6) (x := fun i => ieval (x_5 (ieval r_5 i)) (x_6 i)) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))))
  (β := fun i x => NSA.Obj.El (fixed Prop)) (f := fun i => ieval (x_5 (ieval r_5 i))) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) ⟶ᵢ fixed Prop)) (β := fun i x_7 =>
  NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) → NSA.Obj.El (fixed Prop)) (Plot.app (α := fun i => Obj) (β := fun i x_7 => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4
  (ieval r_5 i)))))) ⟶ᵢ x_7) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) → NSA.Obj.El x_7) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El
  (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_6) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (T := internalSpace Dyn)
  (f := fun x_7 => x) (Plot.asLegal (α := fun i => Obj) ‹Plot (α := fun i => Obj) (S := internalSpace Dyn) x› J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_6) (Plot.app (α := fun i =>
  NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4)
  (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x =>
  NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (legal_auto (fixed Prop) J_6)) (x := fun i => x_5 (ieval r_5 i)) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x_7 => NSA.Obj.El (IPred (x (ieval r (ieval r_1
  (ieval r_2 (ieval r_3 (ieval r_4 x_7)))))))) (T := internalSpace Dyn) (f := fun x => x_5) (Plot.asLegal (α := fun i => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))))) ‹Plot (α := fun i => NSA.Obj.El
  (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))))) (S := internalSpace Dyn) x_5› J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6))))
  (x := fun i => x_6 i) ‹Plot (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))))) (S := internalSpace Dyn) x_6›)) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2
  (ieval r_3 (ieval r_4 (ieval r_5 i)))))))) (β := fun i x => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (S := internalSpace Dyn) (T := C.zoneSpace)
  (f := fun i => x_4 (ieval r_4 (ieval r_5 i))) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x_7 => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 x_7))))) → x_1 (ieval r_1 (ieval r_2 (ieval r_3 x_7))) ⟶ₕ x_2 (ieval r_2
  (ieval r_3 x_7))) (T := Space.hom (internalSpace Dyn) C.zoneSpace) (f := fun x => x_4) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))) ⟶ₕ x_2
  (ieval r_2 (ieval r_3 i))) ‹Plot (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))) ⟶ₕ x_2 (ieval r_2 (ieval r_3 i))) (S := Space.hom
  (internalSpace Dyn) C.zoneSpace) x_4› J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5)
  (legal_ieval_const r_5 J_6) (plot_id J_6)))) (x := fun i => x_6 i) ‹Plot (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))))) (S := internalSpace Dyn) x_6›) (Plot.app (α := fun i =>
  HX.Obj C) (β := fun i => Hom (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (Y : HX.Obj C) → x ⟶ₕ Y) (legal_zero J_6) (x := fun i => x_1 (ieval r_1 (ieval r_2
  (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x => x_1) (Plot.asLegal (α := fun i =>
  HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x_1› J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_6)
  (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i =>
  NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (x := fun i => x_2 (ieval r_2
  (ieval r_3 (ieval r_4 (ieval r_5 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x => x_2) (Plot.asLegal (α := fun i =>
  HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x_2› J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6)
  (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i =>
  NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6))))))))

@[simp] theorem partSum_emptyP (f : I → (X ⟶ₕ Y)) : partSum f IPred.emptyP = 0 := by simp [partSum]
@[simp] theorem partSum_fullP (f : I → (X ⟶ₕ Y)) : partSum f IPred.fullP = sum f := by simp [partSum]

theorem partSum_plus (f : I → (X ⟶ₕ Y)) {p : IPred I} {i : I} (hi : i ∉ p)
    (hf : Legal f) : partSum f (IPred.plus i p) = f i + partSum f p := by
  classical
  unfold partSum
  rw [←sum_ite_eq i f, ←sum_add (hf := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) ‹Plot x›) (legal_auto i J)) (Plot.app (hf J) ‹Plot x›) (legal_auto 0 J))
    (hg := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›) (legal_auto 0 J))]
  apply sum_congr; intro j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

/-- From one-step constancy deduce global equality by telescoping
  the rank of discrepancy (rather than trying induction). -/
theorem ipred_constant (u : IPred I → (X ⟶ₕ Y))
    (step : ∀ p i, i ∉ p → u (IPred.plus i p) = u p)
    (hu : Legal u) : u IPred.fullP = u IPred.emptyP := by
  have h := ipred_telescope (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_rank J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J))
    (legal_auto Y J)) (Plot.app (hu J) ‹Plot x›)) (legal_auto (u IPred.emptyP) J))) (fun p => (u p - u IPred.emptyP).rank)
    (fun p i hi => by rw [step p i hi])
  rw [sub_self,rank_zero] at h
  exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm h (rank_nonneg _)))

/-- Recover a total increment from one-step increments by applying
  `ipred_constant` after correcting by partial sums. -/
theorem sum_of_steps (u : IPred I → (X ⟶ₕ Y)) (f : I → (X ⟶ₕ Y))
    (step : ∀ p i, i ∉ p → u (IPred.plus i p) = f i + u p)
    (hu : Legal u) (hf : Legal f) :
    u IPred.fullP = sum f + u IPred.emptyP := by
  have h := ipred_constant (hu := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (hu J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_partSum J) (legal_auto I J)) (legal_auto X J)) (legal_auto Y J)) (plot_proof fun i => ‹Scale.Small G I›)) (hf J)) ‹Plot x›)) (fun p => u p - partSum f p)
    (fun p i hi => by rw [step p i hi,partSum_plus (hf := by exact fun I => hf I) f hi,add_sub_add_left_eq_sub])
  rw [partSum_fullP, partSum_emptyP, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

end Hom
end OAI.NumberTheory.RankCircuits.HX
