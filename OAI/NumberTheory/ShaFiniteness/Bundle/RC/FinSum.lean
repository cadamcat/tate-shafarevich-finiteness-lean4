-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.NSA.StdPart

/-!
# Finite subsums
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

universe u
variable {G : Scale} {I : Obj.{u}} {ι : Type*}

section
variable {f : I → G.R} {e : ι → I} (hf : Legal f)
include hf

theorem exists_sumOn (he : Function.Injective e) (F : Finset ι) :
    ∃ t : HFinset I, ∃ _ : G.Light t, (∀ i, i ∈ t ↔ ∃ x ∈ F, i = e x) ∧
      Scale.sumOn t f = ∑ x ∈ F, f (e x) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅,inferInstance,?_,?_⟩
    · intro i
      simp
      (suffices q0 : ∀ {x9 : Type u}, ∀ (x10 : x9), @Not (@Membership.mem x9 (Finset x9) _ ∅ x10) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
            have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.instEmptyCollectionEl._proof_1 I) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q7 q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2) I _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); have q14 := (Transfer.finish _ _
            (Transfer.tr_not _ _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.discharge _ _ _ _ _ q3 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q16 :)
          exact Transfer.doneClose _ _ q18); clear I f e hf exists_sumOn he i; intro I i); simp
    · rw [Scale.sumOn_empty hf,Finset.sum_empty]
  | insert x F h ih =>
    obtain ⟨t,l,k,u⟩ := ih
    refine ⟨insert (e x) t,inferInstance,?_,?_⟩
    · simp [k]
    · rw [Scale.sumOn_insert _ _ hf, u, Finset.sum_insert h]
      simpa [k,he.eq_iff]

variable {s : HFinset I} [G.Light s]

theorem sumOn_eq (he : Function.Injective e) (F : Finset ι)
    (h : ∀ x ∈ F, e x ∈ s)
    (supp : ∀ i ∈ s, (∀ x ∈ F, i ≠ e x) → f i = 0) :
    Scale.sumOn s f = ∑ x ∈ F, f (e x) := by
  obtain ⟨t,l,k,r⟩ := exists_sumOn hf he F
  rw [← r]
  refine (Scale.sumOn_subset hf ?_ ?_).symm
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := (k i).mp hi
    exact h x hx
  · simpa only [k, not_exists, not_and] using supp

theorem sum_le_sumOn (he : Function.Injective e) (F : Finset ι)
    (h : ∀ x ∈ F, e x ∈ s) (nn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ x ∈ F, f (e x) ≤ Scale.sumOn s f := by
  obtain ⟨t,l,k,r⟩ := exists_sumOn hf he F
  rw [← r]
  refine Scale.sumOn_le_of_subset hf ?_ (fun i hi _ => nn i hi)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := (k i).mp hi
  exact h x hx
end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]

theorem st_sum (s : Finset ι) {f : ι → K} {r : ι → ℝ}
    (h : ∀ i ∈ s, HasSt (f i) (r i)) :
    HasSt (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact HasSt.zero
  | insert i s hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact (h i (by simp)).add <| ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end OAI.NumberTheory.ShaFiniteness.RC
