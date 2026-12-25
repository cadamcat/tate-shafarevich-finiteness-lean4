-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
# NSA: standard finite types
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW.StdFinite

open NSA

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {I : Type*}
open scoped Classical

private def send (s : Finset I) : HFinset (fixed I) := Transfer.Prog.read PUnit.{1} (fun ρ => Finset I) (fun ρ => s) Transfer.Prog.empty (HFinset (fixed I)) (by
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                            exact Transfer.Prog.fits _ (fun ρ => Finset I) (fun ρ => s) _ (HFinset (fixed I)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                              (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ (Type _) I)))))

private theorem empty : send (∅ : Finset I) = ∅ := by unfold send; (suffices q0 : Eq.{u_1 + 1} (α := Finset I) ∅ ∅ from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                       have q2 := Transfer.Prog.fits _ (fun ρ => Finset I) (fun ρ => ∅) _ (HFinset (fixed I)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                         (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ (Type u_1) I)))
                                                                       have q3 := @HFinset.instEmptyCollectionEl._proof_1 (fixed I)
                                                                       have q4 := @Transfer.tr_std ShelfModel.Stage.first (Type u_1) I
                                                                       have q5 := Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (fixed I) _ (fun i => I) q1 q4
                                                                       have q6 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q1) (Transfer.Prog.rep_read _ _ _ _ _ q3 _ q5)
                                                                       exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl

private theorem insert_send (s : Finset I) (i : I) :
    send (insert i s) = insert (std i) (send s) := by unfold send; (suffices q0 : insert i s = insert i s from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                       let q2 := HFinset (fixed I)
                                                                       have q3 := Transfer.Prog.fits _ (fun ρ => Finset I) (fun ρ => insert i s) _ q2 _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                         (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ (Type u_1) I)))
                                                                       have q4 := Transfer.Prog.fits _ (fun ρ => Finset I) (fun ρ => s) _ q2 _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                         (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ (Type u_1) I)))
                                                                       let q5 := Transfer.Prog.read PUnit.{1} (fun ρ => Finset I) (fun ρ => s) Transfer.Prog.empty q2 q4
                                                                       have q6 := @HFinset.instInsertEl._proof_1 (fixed I) (std i) q5
                                                                       have q7 := @Transfer.tr_std ShelfModel.Stage.first (Type u_1) I
                                                                       have q8 := Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (fixed I) _ (fun i => I) q1 q7
                                                                       have q9 := Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed I) _ (std i) _ (fun i_1 => i) q8 (@Transfer.tr_std ShelfModel.Stage.first I i)
                                                                       have q10 := Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q2 _ q5 _ (fun i => s) q9 (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q1)
                                                                       have q11 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q3 _ q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10)
                                                                       exact Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0))); rfl

private theorem mem_send (s : Finset I) (i : fixed I) :
    i ∈ send s ↔ ∃ j ∈ s, std j = i := by
  induction s using Finset.induction_on with
  | empty => simp [empty]; (suffices q0 : ∀ (x4 : I), @Not (@Membership.mem I (Finset I) _ ∅ x4) from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q5 := @HFinset.instEmptyCollectionEl._proof_1 (fixed I)
                               have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q1)
                                 (@Transfer.tr_std q1 (Type u_1) I) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed I)) _ ∅ _ (fun i => ∅) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q4) :); have q11 := (fun
                                 (q2 : ShelfModel.Sample → I) (q3 : Rep q1 i q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed I) _ i _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                 ρ.2 ∈ ρ.1.2) _ _ q7 :); have q10 := (Transfer.finish _ _ (Transfer.tr_not _ _ q8) (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u_1) I) q11 :)
                               exact Transfer.doneClose _ _ q13); clear i; intro i); simp
  | @insert x s _ ih => simp [insert_send,ih,eq_comm]

variable [Fintype I]

private theorem univ : send (Finset.univ : Finset I) = HFinset.univ _ := by
  unfold send
  (suffices q0 : ∀ (capture : Finite I), @Eq (Finset I) Finset.univ (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1 ⟨⟨PUnit.unit, I⟩, capture⟩))) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @instHFiniteFixedOfFinite _ (@Finite.of_fintype I qi1)
      have q6 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q7 := Transfer.Prog.fits _ (fun ρ => Finset I) (fun ρ => Finset.univ) _ (HFinset (fixed I)) _ q6 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q6 (@Transfer.tr_std _ (Type u_1) I)))
      have q16 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.tr_fact (IsHFinite (fixed I)) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 (Type u_1) I))) :); have q15 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Finite I) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _ q7 _ (@Transfer.Prog.models_empty q4.stage) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (fixed I) _ (fun i => I) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage (Type u_1) I) :);
        have q10 := (@Transfer.Prog.models_assumeProof q4.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty (fixed I)) q2
        (fun i => ⟨PUnit.unit, I⟩) q5 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q2) _ q10 :); have q12 := (Transfer.tr_eq _ _ _ (HFinset.univ (fixed I)) _ _ q8 q11 :);
        have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q5 q13)) :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ (id q2) _ q3 q15 :)
      exact Transfer.doneClose _ _ q16); intro capture)
  congr 1
  exact Subsingleton.elim _ _

theorem surj : Function.Surjective (@std I) := by
  intro i
  simpa using (mem_send Finset.univ i).1 (by simp [univ])

def back : fixed I → I := Function.surjInv surj
@[simp] theorem std_back (i : fixed I) : std (back i) = i := Function.surjInv_eq surj i
@[simp] theorem back_std (i : I) : back (std i) = i := std_inj.mp (std_back _)

theorem legal_fin [Nonempty I] {α : Type*} {S : NSA.Space} [Law α S]
    (f : fixed I → α) (h : ∀ i, Legal (f i)) :
    Legal f := by
  obtain ⟨a⟩ := ‹Nonempty I›
  have core (s : Finset I) :
      ∃ g : fixed I → α, Legal g ∧ ∀ i ∈ s, g (std i) = f (std i) := by
    induction s using Finset.induction_on with
    | empty =>
      have := h (std a)
      exact ⟨fun _ => f (std a), by exact fun I_1 => plot_fun fun J r x a => this J, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,l,e⟩ := ih
      have := h (std i)
      refine ⟨fun j => if j = std i then f (std i) else g j, by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed I) J)) ‹Plot x›) (legal_auto (std i) J)) (this J)
                                                                  (Plot.app (l J) ‹Plot x›), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with (rfl|hj)
      · simp
      by_cases a : j = i
      · simp [a]
      · simp [a,e j hj]
  obtain ⟨g,l,e⟩ := core Finset.univ
  have gf : g = f := funext fun i => by simpa using e (back i) (Finset.mem_univ _)
  rwa [← gf]

theorem sum [Nonempty I] {G : Scale} [Testable (fixed I)] (f : fixed I → G.R) :
    Scale.sum f = ∑ i, f (std i) := by
  have l := legal_fin (h := by intro i; exact fun I => legal_auto (f i) I) f
  have core (s : Finset I) :
      Scale.sumOn (send s) f = ∑ i ∈ s, f (std i) := by
    induction s using Finset.induction_on with
    | empty => simp [empty, Scale.sumOn_empty l]
    | @insert i s h ih =>
      simp [insert_send, Finset.sum_insert h,
        Scale.sumOn_insert _ (show std i ∉ send s from by simp [mem_send,h]) l, ih]
  simpa [univ] using core Finset.univ
