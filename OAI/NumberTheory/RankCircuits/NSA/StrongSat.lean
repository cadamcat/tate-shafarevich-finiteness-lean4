-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.ShelfQueue
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Filter

/-- Root of horizon. -/
def tinyHorizon : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => rootCount (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx) (fixed ℕ) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : Stage) => have q6 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                               have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => rootCount ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                             exact Transfer.doneClose _ _ q8))

theorem le_tinyHorizon (n : ℕˢ) (h : (Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ^ ((delta% (delta% ρ.1).2) + 1) ≤ (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) idx) horizonN))) :
    n ≤ tinyHorizon := by
  unfold horizonN at h
  unfold tinyHorizon
  (suffices q0 : ∀ (n capture : ℕ), n ^ (capture + 1) ≤ max capture (horizonCount capture) → n ≤ rootCount capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx
      have q21 := fun (q14 : Stage) => have q19 := (fun (q15 : Sample → ℕ) (q16 : Rep q14 idx q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q15 (@Transfer.Prog.models_empty q14) q16 :);
        have q18 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => rootCount ρ.2) _ (fixed ℕ) _ q17 (@Transfer.tr_std q14 Type ℕ) :); (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q19 :)
      have q24 := Transfer.doneClose _ _ q21
      have q34 := fun (q1 : Stage) => have q32 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun
        (q4 : Sample → ℕ) (q5 : Rep q1 idx q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q4 q6 q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ)
        (fun ρ => ℕ) (fun ρ => max ρ.2 (horizonCount ρ.2)) q8 (fixed ℕ) horizonN._proof_1) _ (fun i => max (q4 i) (horizonCount (q4 i))) q7 (@Transfer.Prog.rep_read q1 _ _ _ _ _ horizonN._proof_1 _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5)) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ^ (ρ.1.2 + 1) ≤ ρ.2) _ _ q9 :); have q29 := (fun (q11 : Reidx q1) (q12 : ∀ (i : Sample), q2
        (q11.run i) ^ (q4 (q11.run i) + 1) ≤ max (q4 (q11.run i)) (horizonCount (q4 (q11.run i)))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx q3 q11) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q21) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => rootCount ρ.2) q8 (fixed ℕ) q24) _ (fun i => rootCount (q4
        (q11.run i))) q13 q23 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (Transfer.finish _ _ q26 (fun (q27 : Sample) => q0 _ _ (q12 q27)) :); (Transfer.doneBase q11.stage _ q28 :) :);
        (Transfer.dischargeProof _ _ _ h _ q10 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
      exact Transfer.doneClose _ _ q34); clear n h; intro n capture h); exact le_rootCount h

theorem tinyHorizon_le : tinyHorizon ≤ horizonN := by
  unfold horizonN tinyHorizon
  (suffices q0 : ∀ (capture : ℕ), rootCount capture ≤ max capture (horizonCount capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : Stage) => have q9 := (fun (q5 : Sample → ℕ) (q6 : Rep q4 idx q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q5 (@Transfer.Prog.models_empty q4) q6 :);
        have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => rootCount ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
      let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx
      have q15 := Transfer.doneClose _ _ q11
      have q24 := fun (q1 : Stage) => have q22 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 idx q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ =>
        rootCount ρ.2) q14 (fixed ℕ) q15) _ (fun i => rootCount (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ horizonN._proof_1 _ q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => max ρ.2 (horizonCount ρ.2)) q14 (fixed ℕ) horizonN._proof_1) _ (fun i => max (q2 i) (horizonCount (q2 i))) q16 q17 :);
        have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
      exact Transfer.doneClose _ _ q24); intro capture)
  exact le_trans (Nat.le_self_pow (by omega : _ + 1 ≠ (0 : ℕ)) _) (root_pow _)

private theorem repr_root : Rep .first tinyHorizon (fun s => rootCount s.idx) := by
  have r := repr_idx
  unfold tinyHorizon; (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : Stage) => have q6 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                         have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => rootCount ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                       have q9 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ Sample.idx (@Transfer.Prog.models_empty Stage.first) r
                       exact Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q9)

private theorem sat_nat (P : Requests → Hy (Set ℕ)) (h : ∀ a : Finset Requests,
    ∃ x : ℕˢ, x < tinyHorizon ∧ ∀ k ∈ a, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Set ℕ) × ℕ) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Set ℕ) (fun ρ => ℕ) (fixed ℕ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Set ℕ) (fixed (Set ℕ)) Transfer.Prog.empty (P k)) x))) :
    ∃ x : ℕˢ, x < tinyHorizon ∧ ∀ k, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Set ℕ) × ℕ) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Set ℕ) (fun ρ => ℕ) (fixed ℕ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Set ℕ) (fixed (Set ℕ)) Transfer.Prog.empty (P k)) x)) := by
  classical
  choose J A rep using fun k => exists_rep_hy (P k)
  let cond (w : World) k := A k (trim (J k) w)
  obtain ⟨i,hi⟩ := source.after fun k => (J k).coord
  have cond_eq (s) (x y : Outer) (e : ∀ j < i, x j = y j) :
      cond ⟨s,x⟩ = cond ⟨s,y⟩ :=
    funext fun k => congrArg _ (trim_congr (J k) _ _ _ fun j hj => e j (hj.trans_lt (hi k)))
  let Sat (n : ℕ) (C : Requests → Set ℕ) (a : Finset Requests) (v : ℕ) :=
    v < rootCount n ∧ ∀ k ∈ a, v ∈ C k
  let pick (n C a) : ℕ := if e : ∃ v, Sat n C a v then e.choose else 0
  let z (w : World) := pick w.idx (cond w) (w.outer i)
  have sz (w) : z w < rootCount w.idx := by
    unfold z pick
    split
    · rename_i e; exact e.choose_spec.1
    · exact rootCount_pos _
  let j : Stage :=
    ⟨.first,z,i,fun _ => 1,fun w => by simpa using sz w, fun s x y e => by
      change pick s.idx _ (x i) = pick s.idx _ (y i)
      rw [cond_eq s x y (fun _ h => e _ h.le), e i le_rfl]⟩
  refine ⟨germ j Sample.z, ?_, fun k => ?_⟩
  · have := (test₂ (rep_germ j Sample.z) repr_root (· < ·)).mpr (.of_forall sz)
    (suffices q0 : ∀ (capture capture_1 : ℕ), capture < capture_1 → capture < capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q21 := fun (q1 : Stage) => have q19 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 (germ j Sample.z) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (germ j Sample.z) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q17 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 tinyHorizon q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tinyHorizon _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (germ j Sample.z) _ (fun i => q2 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tinyHorizon _ (fun i => q4 (q9.run i)) q11 (Rep.reidx q5 q9) :);
          have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : Sample) => q0 _ _ (q10 q14)) :); (Transfer.doneBase q9.stage _ q15 :) :);
          (Transfer.dischargeProof _ _ _ this _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
        exact Transfer.doneClose _ _ q21); clear this; intro capture capture this); exact this
  · have win : ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) (w.outer i) v := by
      refine source.fresh i (fun a x => ∀ᶠ s in Plane.full, ∃ v, Sat s.idx (cond ⟨s,x⟩) a v)
        ?_ ∅ ?_
      · intro a x y e
        simp only [fun s => cond_eq s x y e]
      intro a _
      change ∀ᶠ w in full, ∃ v, Sat w.idx (cond w) a v
      obtain ⟨x,l,u⟩ := h a
      obtain ⟨jx,b,r⟩ := exists_rep_hy x
      have conc : ∀ᶠ w in full, ∀ k' ∈ a, b (trim jx w) ∈ cond w k' := by
        refine (eventually_all_finite a.finite_toSet).mpr fun k' g => ?_
        apply (test₂ r (rep k') (· ∈ ·)).mp
        have z' := u k' g
        (suffices q0 : ∀ (capture : Set ℕ), ∀ x ∈ capture, x ∈ capture from (by
            set_option backward.isDefEq.respectTransparency false in
            have q21 := fun (q1 : Stage) => have q19 := (fun (q2 : Sample → Set ℕ) (q3 : Rep q1 (P k') q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Set ℕ) (fixed (Set ℕ)) _ (P k') _ q2 (@Transfer.Prog.models_empty q1) q3 :);
              have q17 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 x q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q7 :);
              have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), q4 (q9.run i) ∈ q2 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
              (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Set ℕ) (fixed (Set ℕ)) _ (P k') _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
              ρ.1.2 ∈ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : Sample) => q0 _ _ (q10 q14)) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ z' _ q8 q16 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Set ℕ)) q19 :)
            exact Transfer.doneClose _ _ q21); clear x l u r z'; intro capture x z'); exact z'
      filter_upwards [(test₂ r repr_root (· < ·)).mp (by (suffices q0 : ∀ (x capture : ℕ), x < capture → x < capture from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q21 := fun (q1 : Stage) => have q19 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                                               (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 tinyHorizon q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                               (fixed ℕ) _ tinyHorizon _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), q2
                                                               (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                                               (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tinyHorizon _ (fun i => q4 (q9.run i)) q11 (Rep.reidx q5 q9) :);
                                                               have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : Sample) => q0 _ _ (q10 q14)) :);
                                                               (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                                             exact Transfer.doneClose _ _ q21); clear x l u r; intro x capture l); exact l), conc]
      exact fun w h g => ⟨_,h,g⟩
    have sees : ∀ᶠ w in full, k ∈ w.outer i :=
      source.fresh i (fun a _ => ∀ᶠ _ in Plane.full, k ∈ a) (fun _ _ _ _ => .rfl)
        {k} (fun _ g => .of_forall fun _ => .of_forall fun _ => g (Finset.mem_singleton_self _))
    have := (test₂ (rep_germ j Sample.z) (rep k) (· ∈ ·)).mpr (by
      filter_upwards [win,sees] with w e g
      change z w ∈ cond w k
      simp only [z,pick,dif_pos e]; exact e.choose_spec.2 k g)
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : Set ℕ), capture ∈ capture_1 → capture ∈ capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q21 := fun (q1 : Stage) => have q19 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 (germ j Sample.z) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (germ j Sample.z) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q17 := (fun (q4 : Sample → Set ℕ) (q5 : Rep q1 (P k) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Set ℕ) (fixed (Set ℕ)) _ (P k) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ∈ ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), q2 (q9.run i) ∈ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Set ℕ) (fixed (Set ℕ)) _ (P k) _ (fun i => q4 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (germ j Sample.z) _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :);
          have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : Sample) => q0 _ _ (q10 q14)) :); (Transfer.doneBase q9.stage _ q15 :) :);
          (Transfer.dischargeProof _ _ _ this _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Set ℕ)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
        exact Transfer.doneClose _ _ q21); clear this; intro capture capture this); exact this

private def memSet (p : Hy (Set ℕ)) (x : ℕˢ) : Prop := Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Set ℕ) × ℕ) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Set ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Set ℕ) (fixed (Set ℕ)) Transfer.Prog.empty p) x)

/-- Saturation at continuum-many internal predicates on small domains.
Use a coordinate later than those used in the predicates for choosing
a finite list of indices; take a joint solution on that list
(see `sat_nat`). This doesn't assume a small continuum or CH. -/
theorem strong_sat {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    (P : (ℕ → ℕ) → IPred I) (h : ∀ a : Finset (ℕ → ℕ), ∃ i, ∀ k ∈ a, i ∈ P k) :
    ∃ i, ∀ k, i ∈ P k := by
  obtain ⟨i₀,-⟩ := h ∅
  obtain ⟨f,hf⟩ : ∃ f : fixed ℕ ⟶ᵢ I, ∀ i, ∃ n < tinyHorizon, f n = i := by
    revert i₀
    (suffices q0 : ∀ {I : Type u_1}, Finite I → ∀ (capture : ℕ), Nat.card I ≤ capture → ∀ (i₀ : I), ∃ (f : ℕ → I), ∀ (i : I), ∃ n < capture, f n = i from (by
        set_option backward.isDefEq.respectTransparency false in
        have q63 := fun (q1 : Stage) => have q61 := (fun (q2 : Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q60 := (fun (q5 : Reidx q1) (q6 : ∀ (i : Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
          (Type u_1)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q10 :); have q58 := (fun (q7 : Sample → ℕ) (q8 : Rep q5.stage tinyHorizon q7) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ tinyHorizon _ q7 q11 q8 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q57 := (fun (q14 : Reidx q5.stage) (q15 : ∀ (i : Sample), Nat.card (q2 (q5.run
          (q14.run i))) ≤ q7 (q14.run i)) => have q52 := (fun (q16 : Obj.El I) (q17 : Reidx q14.stage) (q18 : (i : Sample) → q2 (q5.run (q14.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type ℕ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
          (Type u_1)) _ I _ (fun i => q2 (q5.run (q14.run (q17.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q17) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q50 := (fun (q23 : Obj.El
          (Arr (fixed ℕ) I)) (q24 : Reidx q17.stage) (q25 : (i : Sample) → ℕ → q2 (q5.run (q14.run (q17.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q17) q24 :);
          have q48 := (fun (q28 : Obj.El I) (q29 : Reidx q24.stage) (q30 : (i : Sample) → q2 (q5.run (q14.run (q17.run (q24.run (q29.run i)))))) (q31 : Rep q29.stage q28 q30) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q8 q14) q17) q24) q29 :); have q46 := (fun (q32 : Obj.El (fixed ℕ)) (q33 : Reidx q29.stage) (q34 : Sample → ℕ) (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ q34
          (@Transfer.Prog.models_empty q33.stage) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tinyHorizon _ (fun i => q7 (q14.run (q17.run (q24.run (q29.run (q33.run i)))))) q36 (Rep.reidx q37 q33) :);
          have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q33.stage)
          (@Transfer.tr_std q33.stage Type ℕ) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q14.run (q17.run (q24.run (q29.run (q33.run i))))))) q40
          (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q27 q29) q33) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) I) _ q23 _ (fun i => q25 (q29.run (q33.run i))) q41 (Rep.reidx
          (@Rep.reidx _ _ _ q23 q25 q26 q29) q33) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q32 _ q34 q42 q35 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (fixed ℕ) I q23 q32) _ q43 :); have q45 := (Transfer.tr_eq _ _ (ieval q23 q32) _ _ _ q44 (@Rep.reidx _ I _ q28 q30 q31 q33) :); (Transfer.tr_and _ _ _ _ q39 q45 :) :); (Transfer.tr_ex _ _ (fun n =>
          n < tinyHorizon ∧ ieval q23 n = q28) (fun i n => n < q7 (q14.run (q17.run (q24.run (q29.run i)))) ∧ q25 (q29.run i) n = q30 i) (@Transfer.tr_std q29.stage Type ℕ) q46 :) :); (Transfer.tr_all _ _ (fun i =>
          ∃ n < tinyHorizon, ieval q23 n = i) (fun i i_1 => ∃ n < q7 (q14.run (q17.run (q24.run i))), q25 i n = i_1) q27 q48 :) :); (@Transfer.tr_ex q17.stage (Arr (fixed ℕ) I) (fun i => ℕ → q2 (q5.run (q14.run (q17.run i)))) (fun f =>
          ∀ (i : Obj.El I), ∃ n < tinyHorizon, ieval f n = i) (fun i f => ∀ (i_1 : q2 (q5.run (q14.run (q17.run i)))), ∃ n < q7 (q14.run (q17.run i)), f n = i_1) q22 q50 :) :); have q53 := (Transfer.tr_all _ _ (fun i₀ =>
          ∃ f, ∀ (i : Obj.El I), ∃ n < tinyHorizon, ieval f n = i) (fun (i : Sample) (i₀ : q2 (q5.run (q14.run i))) => ∃ (f : ℕ → q2 (q5.run (q14.run i))), ∀ (i_1 : q2 (q5.run (q14.run i))), ∃ n < q7 (q14.run i), f n = i_1) (Rep.reidx
          (Rep.reidx q3 q5) q14) q52 :); have q55 := (fun (q54 : Sample) => q0 (q6 (q14.run q54)) _ (q15 q54) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ hc _ q13 q57 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q58 :) :); (Transfer.dischargeProof _ _ _ hf _ q4 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q61 :)
        exact Transfer.doneClose _ _ q63); clear I hf hc P h; intro I hf capture hc)
    intro i
    let := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at hc
    let e := (Fintype.equivFin I).symm
    exact ⟨fun n => if h : n < _ then e ⟨n,h⟩ else i,
      fun j => ⟨_,(e.symm j).isLt.trans_le hc, by simp⟩⟩
  let Q k : Hy (Set ℕ) := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (ℕ → (delta% (delta% ρ.1).2))) (fun ρ => Set ℕ) (fun ρ => {n | (delta% (delta% ρ.1).2) ((delta% ρ.2) n)}) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun ρ => ℕ → (delta% (delta% ρ.1).2)) (Arr (fixed ℕ) I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (IPred I)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (P k)) f) (fixed (Set ℕ)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q25 := fun (q1 : Stage) => have q23 := (fun (q2 : Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                                 have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q22 := (fun (q7 : Reidx q1) (q8 : (i : Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage (P k) q8) =>
                                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type ℕ) :);
                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ q11 :); have q20 := (fun (q13 : Reidx q7.stage) (q14 : (i : Sample) → ℕ → q2 (q7.run (q13.run i))) (q15 : Rep q13.stage f q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                 (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                 ρ.2 → Prop) (IPred I) _ (P k) _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2) (Arr (fixed ℕ) I) _ f _ q14 q17 q15 :);
                                 have q19 := (Transfer.Prog.fits _ (fun ρ => Set ℕ) (fun ρ => {n | ρ.1.2 (ρ.2 n)}) _ (fixed (Set ℕ)) _ q18 (@Transfer.tr_std q13.stage Type (Set ℕ)) :); (Transfer.doneBase q13.stage _ q19 :) :);
                                 (Transfer.discharge _ _ (Arr (fixed ℕ) I) _ _ q12 q20 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q23 :)
                               exact Transfer.doneClose _ _ q25))
  have e k x : memSet (Q k) x ↔ f x ∈ P k := by
    unfold Q; (suffices q0 : ∀ {I : Type u_1} (capture : I → Prop) (f : ℕ → I) (x : ℕ), x ∈ {n | capture (f n)} ↔ capture (f x) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q4 := GermKit.U.standard (Type u_1)
                  let q6 := fixed Prop
                  let q18 := Arr (fixed ℕ) I
                  have q44 := fun (q21 : Stage) => have q42 := (fun (q22 : Sample → Type u_1) (q23 : Rep q21 I q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q22 (@Transfer.Prog.models_empty q21) q23 :);
                    have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q24 (@Transfer.tr_std q21 Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    ρ.1.2 → ρ.2) _ _ q25 :); have q41 := (fun (q27 : Reidx q21) (q28 : (i : Sample) → q22 (q27.run i) → Prop) (q29 : Rep q27.stage (P k) q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type ℕ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q22
                    (q27.run i)) q30 (Rep.reidx q23 q27) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q40 := (fun (q33 : Reidx q27.stage) (q34 : (i : Sample) → ℕ → q22 (q27.run (q33.run i)))
                    (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q22 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q23 q27) q33) :);
                    have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ (P k) _ (fun i => q28 (q33.run i)) q36 (Rep.reidx q29 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℕ → ρ.1.2) q18 _ f _ q34 q37 q35 :); have q39 := (Transfer.Prog.fits _ (fun ρ => Set ℕ) (fun ρ => {n | ρ.1.2 (ρ.2 n)}) _ (fixed (Set ℕ)) _ q38 (@Transfer.tr_std q33.stage Type (Set ℕ)) :);
                    (Transfer.doneBase q33.stage _ q39 :) :); (Transfer.discharge _ _ q18 _ _ q32 q40 :) :); (Transfer.discharge _ _ (IPred I) _ _ q26 q41 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type (u_1 + 1)) (Type u_1)) q42 :)
                  let q49 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => ℕ → ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (P k)) f
                  have q50 := Transfer.doneClose _ _ q44
                  let q51 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × (ℕ → ρ.1.2)) (fun ρ => Set ℕ) (fun ρ => {n | ρ.1.2 (ρ.2 n)}) q49 (fixed (Set ℕ)) q50
                  have q77 := fun (q1 : Stage) => have q75 := (fun (q2 : Sample → Type u_1) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                    have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                    have q74 := (fun (q9 : Reidx q1) (q10 : (i : Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage (P k) q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                    (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type ℕ) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :);
                    have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q73 := (fun (q15 : Reidx q9.stage) (q16 : (i : Sample) → ℕ → q2 (q9.run (q15.run i))) (q17 : Rep q15.stage f q16) =>
                    have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :);
                    have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ (P k) _ (fun i => q10 (q15.run i)) q45 (Rep.reidx q11 q15) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℕ → ρ.1.2) q18 _ f _ q16 q46 q17 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Set ℕ) (fixed (Set ℕ)) _ q51 _ (fun i =>
                    {n | q10 (q15.run i) (q16 i n)}) (@Transfer.Prog.models_empty q15.stage) q48 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                    (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℕ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q9.run (q15.run i))) q55 (Rep.reidx
                    (Rep.reidx q3 q9) q15) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _ q16 q56 q17 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i =>
                    Prop) q45 (@Transfer.tr_std q15.stage Type Prop) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q6) _ (P k) _ (fun i => q10 (q15.run i)) q60 (Rep.reidx q11 q15) :); have q71 := (fun
                    (q19 : Sample → ℕ) (q20 : Rep q15.stage x q19) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q19 q52 q20 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q53 :);
                    have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ x _ q19 q57 q20 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) I f x) _ q58 :);
                    have q62 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2)
                    (Arr I q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q6) (P k)) (ieval f x) (fun i =>
                    ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, Prop⟩, q10 (q15.run i)⟩) (fun i => q16 i (q19 i)) q61 q59 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 (P k) (ieval f x)) _ q62 :);
                    have q64 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval (P k) (ieval f x)) _ (fun i => q10 (q15.run i) (q16 i (q19 i))) (@Transfer.Prog.models_empty q15.stage) q63 :);
                    have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q64 :); have q66 := (Transfer.tr_iff (memSet q51 x) (ieval f x ∈ P k) _ _ q54 q65 :); have q69 := (fun (q67 : Sample) => @q0 (q2 (q9.run (q15.run q67))) (q10
                    (q15.run q67)) (q16 q67) (q19 q67) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q71 :) :);
                    (Transfer.discharge _ _ q18 _ _ q14 q73 :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q75 :)
                  exact Transfer.doneClose _ _ q77); rename_i qc0; clear I qc0 hc P h i₀ f hf Q x; intro I capture f x); rfl
  obtain ⟨n,_,hn⟩ := sat_nat Q (fun a => by
    obtain ⟨i,hi⟩ := h a
    obtain ⟨n,l,rfl⟩ := hf i
    exact ⟨n,l,fun k g => (e _ _).mpr (hi k g)⟩)
  exact ⟨_,fun k => (e _ _).mp (hn k)⟩

theorem testable_of_tiny {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon) : Testable I := by
  refine ⟨hf,1,?_⟩
  have h := hc.trans tinyHorizon_le
  (suffices q0 : ∀ {x5 : Type u_1}, ∀ (capture : ℕ), (@LE.le ℕ Nat.instPreorder.toLE (Nat.card x5) capture) → Nat.card x5 ≤ capture ^ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q1 : Stage) => have q21 := (fun (q2 : Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q19 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 horizonN q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q18 := (fun (q11 : Reidx q1) (q12 : ∀ (i : Sample), Nat.card (q2 (q11.run i)) ≤ q4 (q11.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ I q2 q3 q11))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q11.run i)) q13 (Rep.reidx q5 q11) :);
        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ 1) _ _ q14 :); have q17 := (Transfer.finish (underN horizonN (hcard I) 1) _ q15 (fun (q16 : Sample) => q0 _ (q12 q16)) :); (Transfer.doneBase q11.stage _ q17 :) :);
        (Transfer.dischargeProof _ _ _ h _ q10 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q21 :)
      exact Transfer.doneClose _ _ q23); clear I hf hc h; intro I capture h); simpa

abbrev ShelfGrid := HFin horizonN ×ᵢ HFin horizonN

theorem shelf_cover : ∃ f : (ℕ → ℕ) → ShelfGrid ⟶ᵢ fixed Letter, ∀ x, ∃ k i, f k i = x := by
  suffices aux : ∀ k : Plane.Stage, ∃ f : ShelfGrid ⟶ᵢ fixed Letter,
      ∀ x : Hy Letter, (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × Letter) (fun ρ => (delta% ρ.2) ∈ List.flatten (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × List (List Letter)) (fun ρ => Letter)
        (fixed Letter) (Transfer.Prog.push PUnit.{1} (fun ρ => List (List Letter)) (fixed (List (List Letter))) Transfer.Prog.empty (queue k)) x)) → ∃ i, f i = x by
    choose f h using aux
    exact ⟨f, fun x => let ⟨k,g⟩ := queue_hits x; ⟨k,h k x g⟩⟩
  intro k
  have g : capacity ≤ idx := by
    have h := capacity_small id
    (suffices q0 : ∀ (capture capture_1 : ℕ), id capture ≤ capture_1 → capture ≤ capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := fun (q6 : Stage) => have q11 := (fun (q7 : Sample → ℕ) (q8 : Rep q6 capacity q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q7 (@Transfer.Prog.models_empty q6) q8 :);
          have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => id ρ.2) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q11 :)
        let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty capacity
        have q17 := Transfer.doneClose _ _ q13
        have q33 := fun (q1 : Stage) => have q31 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 capacity q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => id ρ.2) q16
          (fixed ℕ) q17) _ (fun i => id (q2 i)) (@Transfer.Prog.models_empty q1) q15 :); have q29 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 idx q4) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q4 q18 q5 :);
          have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q28 := (fun (q21 : Reidx q1) (q22 : ∀ (i : Sample), id (q2 (q21.run i)) ≤ q4 (q21.run i)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ capacity _ (fun i => q2 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q4 (q21.run i)) q23
          (Rep.reidx q5 q21) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : Sample) => q0 _ _ (q22 q26)) :); (Transfer.doneBase q21.stage _ q27 :) :);
          (Transfer.dischargeProof _ _ _ h _ q20 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
        exact Transfer.doneClose _ _ q33); clear h; intro capture capture h); exact h
  have c : capacity ≤ horizonN := g.trans (by unfold horizonN; (suffices q0 : ∀ (capture : ℕ), @LE.le ℕ Nat.instPreorder.toLE capture (max capture (horizonCount capture)) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q11 := fun (q1 : Stage) => have q9 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2
                                                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ =>
                                                                     max ρ.2 (horizonCount ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty idx) (fixed ℕ) horizonN._proof_1) _ (fun i => max (q2 i) (horizonCount
                                                                     (q2 i))) q4 (@Transfer.Prog.rep_read q1 _ _ _ _ _ horizonN._proof_1 _ q4) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                                                                     have q8 := (Transfer.finish _ _ q6 (fun (q7 : Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                                   exact Transfer.doneClose _ _ q11); intro capture); exact le_max_left ..)
  have h := queue_short k
  have b := queue_bound k
  generalize queue k = q at *
  (suffices qqq0 : ∀ (q : List (List Letter))
     (capture : ℕ), List.length q ≤ capture → ∀ (capture_1 : ℕ), (∀ b ∈ q, List.length b ≤ capture_1) → capture ≤ capture_1 → ∃ (f : Fin capture_1 × Fin capture_1 → Letter), ∀ x ∈ List.flatten q, ∃ (i : Fin capture_1 × Fin capture_1), f i = x from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed (List (List Letter))
      let qq24 := GermKit.U.standard Type
      let qq25 := HFin horizonN
      let qq30 := fixed Letter
      let qq34 := Arr ShelfGrid qq30
      have qq84 := fun (qq1 : Stage) => have qq82 := (fun (qq2 : Sample → List (List Letter)) (qq3 : Rep qq1 q qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) qq4 _ q _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq80 := (fun (qq5 : Sample → ℕ) (qq6 : Rep qq1 capacity qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ qq5 qq7 qq6 :);
        have qq9 := (Transfer.Prog.tr_readProp _ (fun ρ => List.length ρ.1.2 ≤ ρ.2) _ _ qq8 :); have qq79 := (fun (qq10 : Reidx qq1) (qq11 : ∀ (i : Sample), List.length (qq2 (qq10.run i)) ≤ qq5 (qq10.run i)) =>
        have qq14 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) qq4 _ q _ (fun i => qq2 (qq10.run i)) (@Transfer.Prog.models_empty qq10.stage) (Rep.reidx qq3 qq10) :); have qq77 := (fun (qq12 : Sample → ℕ)
        (qq13 : Rep qq10.stage horizonN qq12) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ qq12 qq14 qq13 :); have qq16 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ b ∈ ρ.1.2, List.length b ≤ ρ.2) _ _ qq15 :); have qq76 := (fun (qq17 : Reidx qq10.stage) (qq18 : ∀ (i : Sample), ∀ b ∈ qq2 (qq10.run (qq17.run i)), List.length b ≤ qq12 (qq17.run i)) => have qq19 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun i => qq5 (qq10.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq6 qq10) qq17) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ horizonN _ (fun i => qq12 (qq17.run i)) qq19 (Rep.reidx qq13 qq17) :); have qq21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq20 :); have qq75 := (fun (qq22 : Reidx qq17.stage) (qq23 : ∀ (i : Sample), qq5
        (qq10.run (qq17.run (qq22.run i))) ≤ qq12 (qq17.run (qq22.run i))) => have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq25 _ (fun i => Fin (qq12 (qq17.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq22.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq13 qq17) qq22))) :); have qq27 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq24 _ qq25 _ (fun i => Fin (qq12 (qq17.run (qq22.run i)))) qq26 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq22.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx qq13 qq17) qq22))) :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ ShelfGrid _ (fun i => Fin (qq12
        (qq17.run (qq22.run i))) × Fin (qq12 (qq17.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq28 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq30 _ (fun i => Letter) qq29
        (@Transfer.tr_std qq22.stage Type Letter) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq42 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq10) qq17) qq22 :); have qq69 := (fun
        (qq33 : Obj.El qq34) (qq35 : Reidx qq22.stage) (qq36 : (i : Sample) → Fin (qq12 (qq17.run (qq22.run (qq35.run i)))) × Fin (qq12 (qq17.run (qq22.run (qq35.run i)))) → Letter) (qq37 : Rep qq35.stage qq33 qq36) =>
        have qq46 := (Rep.reidx (Rep.reidx (Rep.reidx qq13 qq17) qq22) qq35 :); have qq67 := (fun (qq38 : Hy Letter) (qq39 : Reidx qq35.stage) (qq40 : Sample → Letter) (qq41 : Rep qq39.stage qq38 qq40) =>
        have qq43 := (Transfer.Prog.models_push _ (fun ρ => List (List Letter)) qq4 _ q _ (fun i => qq2 (qq10.run (qq17.run (qq22.run (qq35.run (qq39.run i)))))) (@Transfer.Prog.models_empty qq39.stage) (Rep.reidx
        (Rep.reidx qq42 qq35) qq39) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Letter) qq30 _ qq38 _ qq40 qq43 qq41 :); have qq45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ List.flatten ρ.1.2) _ _ qq44 :);
        have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => qq12 (qq17.run (qq22.run (qq35.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) (Rep.reidx qq46 qq39) :);
        have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq47 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq25 _ (fun i => Fin (qq12 (qq17.run (qq22.run (qq35.run (qq39.run i))))))
        (@Transfer.Prog.models_empty qq39.stage) qq48 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq25 _ (fun i => Fin (qq12 (qq17.run (qq22.run (qq35.run (qq39.run i)))))) qq49 qq48 :);
        have qq51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq50 :); have qq65 := (fun (qq52 : Obj.El ShelfGrid) (qq53 : Reidx qq39.stage) (qq54 : (i : Sample) → Fin (qq12 (qq17.run (qq22.run (qq35.run (qq39.run
        (qq53.run i)))))) × Fin (qq12 (qq17.run (qq22.run (qq35.run (qq39.run (qq53.run i))))))) (qq55 : Rep qq53.stage qq52 qq54) => have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq25 _ (fun i => Fin (qq12 (qq17.run
        (qq22.run (qq35.run (qq39.run (qq53.run i))))))) (@Transfer.Prog.models_empty qq53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq53.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx qq46 qq39) qq53))) :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq25 _ (fun i => Fin (qq12 (qq17.run (qq22.run (qq35.run (qq39.run (qq53.run i))))))) qq56
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq53.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq46 qq39) qq53))) :); have qq58 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ ShelfGrid _ (fun i => Fin (qq12 (qq17.run (qq22.run (qq35.run (qq39.run (qq53.run i)))))) × Fin (qq12 (qq17.run (qq22.run (qq35.run
        (qq39.run (qq53.run i))))))) (@Transfer.Prog.models_empty qq53.stage) qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Type) qq24 _ qq30 _ (fun i => Letter) qq59 (@Transfer.tr_std qq53.stage Type Letter) :);
        have qq61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq34 _ qq33 _ (fun i => qq36 (qq39.run (qq53.run i))) qq60 (@Rep.reidx _ qq34 _ qq33 _ (@Rep.reidx _ qq34 _ qq33 qq36 qq37 qq39) qq53) :);
        have qq62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) ShelfGrid _ qq52 _ qq54 qq61 qq55 :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 ShelfGrid qq30 qq33 qq52) _ qq62 :); (Transfer.tr_eq _ _
        (ieval qq33 qq52) _ _ _ qq63 (Rep.reidx qq41 qq53) :) :); have qq66 := (Transfer.tr_ex ShelfGrid _ (fun i => ieval qq33 i = qq38) (fun i i_1 => qq36 (qq39.run i) i_1 = qq40 i) qq51 qq65 :);
        (Transfer.tr_arrow _ _ _ _ qq45 qq66 :) :); (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × Letter) (fun ρ => ρ.2 ∈ List.flatten ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List
        (List Letter)) (fun ρ => Letter) qq30 (Transfer.Prog.push PUnit.{1} (fun ρ => List (List Letter)) qq4 Transfer.Prog.empty q) x) → ∃ i, ieval qq33 i = x) (fun i x => x ∈ List.flatten (qq2 (qq10.run (qq17.run (qq22.run
        (qq35.run i))))) → ∃ i_1, qq36 i i_1 = x) (@Transfer.tr_std qq35.stage Type Letter) qq67 :) :); have qq70 := (@Transfer.tr_ex qq22.stage qq34 (fun i => Fin (qq12 (qq17.run (qq22.run i))) × Fin (qq12 (qq17.run
        (qq22.run i))) → Letter) (fun f => ∀ (x : Hy Letter), Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × Letter) (fun ρ => ρ.2 ∈ List.flatten ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × List (List Letter))
        (fun ρ => Letter) qq30 (Transfer.Prog.push PUnit.{1} (fun ρ => List (List Letter)) qq4 Transfer.Prog.empty q) x) → ∃ i, ieval f i = x) (fun i f => ∀ x ∈ List.flatten (qq2 (qq10.run (qq17.run
        (qq22.run i)))), ∃ i, f i = x) qq32 qq69 :); have qq73 := (fun (qq71 : Sample) => qqq0 _ _ (qq11 (qq17.run (qq22.run qq71))) _ (qq18 (qq22.run qq71)) (qq23 qq71) :); (Transfer.doneBase qq22.stage _
        (Transfer.finish _ _ qq70 qq73) :) :); (Transfer.dischargeProof _ _ _ c _ qq21 qq75 :) :); (Transfer.dischargeProof _ _ _ b _ qq16 qq76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10.stage Type ℕ) qq77 :) :);
        (Transfer.dischargeProof _ _ _ h _ qq9 qq79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type (List (List Letter))) qq82 :)
      exact Transfer.doneClose _ _ qq84); clear c q h b; intro q capture h capture b c)
  let default : Letter := ⟨0,(0 : ℕ)⟩
  refine ⟨fun p => (((q[p.1.val]?).getD [])[p.2.val]?).getD default, fun x hx => ?_⟩
  obtain ⟨m,hm,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,hi,ri⟩ := List.getElem_of_mem hm
  obtain ⟨j,hj,rj⟩ := List.getElem_of_mem hx
  exact ⟨⟨⟨i,hi.trans_le (h.trans c)⟩,⟨j,hj.trans_le (b m hm)⟩⟩,
    by simp [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ri,rj]⟩

universe u v

private theorem partial_choose {I : Obj.{u}} [Testable I] {J : Obj.{v}} [Testable J]
    (x : J) (p : I → J → Prop) (hp : Legal p) :
    ∃ f : I ⟶ᵢ J, ∀ i j, p i j → p i (f i) := by
  let L i := ppred (p i)
  have : Legal L := by unfold L; exact fun I_1 => plot_fun fun J_1 r x a => plot_ppred (legal_auto J J_1) (Plot.app (hp J_1) ‹Plot x›)
  obtain ⟨F,e⟩ := this.internal
  have e' i j : p i j ↔ j ∈ F i := by
    rw [← congrFun e i]
    exact (mem_ppred (by exact fun I_1 => Plot.app (hp I_1) (legal_auto i I_1)) j).symm
  simp only [e']
  revert x
  (suffices q0 : ∀ {J : Type v} {I : Type u} (F : I → J → Prop) (x : J), ∃ (f : I → J), ∀ (i : I) (j : J), F i j → F i (f i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed Prop
      let q46 := Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) q8
      have q79 := fun (q1 : Stage) => have q77 := (fun (q2 : Sample → Type v) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
        have q75 := (fun (q4 : Sample → Type u) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (IPred J) _ (fun i => q2 i → Prop) q6 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q73 := (fun
        (q13 : Reidx q1) (q14 : (i : Sample) → q4 (q13.run i) → q2 (q13.run i) → Prop) (q15 : Rep q13.stage F q14) => have q67 := (fun (q16 : Obj.El J) (q17 : Reidx q13.stage) (q18 : (i : Sample) → q2 (q13.run (q17.run i)))
        (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q13.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
        (Rep.reidx q5 q13) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q13.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q3 q13) q17) :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q65 := (fun (q23 : Obj.El (Arr I J)) (q24 : Reidx q17.stage) (q25 : (i : Sample) → q4 (q13.run (q17.run (q24.run i))) → q2 (q13.run (q17.run
        (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q63 := (fun (q27 : Obj.El I) (q28 : Reidx q24.stage) (q29 : (i : Sample) → q4 (q13.run (q17.run (q24.run (q28.run i))))) (q30 : Rep q28.stage q27 q29) => have q31 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q17) q24) q28 :); let q36 := (ieval F q27 :); have q61 := (fun (q32 : Obj.El J) (q33 : Reidx q28.stage) (q34 : (i : Sample) → q2 (q13.run (q17.run (q24.run (q28.run (q33.run i))))))
        (q35 : Rep q33.stage q32 q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q13.run (q17.run (q24.run (q28.run (q33.run i))))))
        (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ J _ q31 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q37 (@Transfer.tr_std q33.stage Type Prop) :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q13.run (q17.run (q24.run (q28.run
        (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q17) q24) q28) q33) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type v)
        (GermKit.U.standard (Type v)) _ (IPred J) _ (fun i => q2 (q13.run (q17.run (q24.run (q28.run (q33.run i))))) → Prop) q40 q39 :); have q42 := (Rep.reidx (@Rep.reidx _ _ _ F _ (@Rep.reidx _ _ _ F _
        (@Rep.reidx _ _ _ F q14 q15 q17) q24) q28) q33 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (IPred J)) _ F _ (fun i => q14 (q17.run (q24.run (q28.run (q33.run i))))) q41 q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q27 _ (fun i => q29 (q33.run i)) q43 (@Rep.reidx _ I _ q27 q29 q30 q33) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred J) F q27) _ q44 :);
        have q47 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type v) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr J q8) q46 q36 (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q17.run (q24.run (q28.run (q33.run i)))))⟩, Prop⟩) (fun i =>
        q14 (q17.run (q24.run (q28.run (q33.run i)))) (q29 (q33.run i))) q38 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q32 _ q34 q47 q35 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 J q8 q36 q32) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval q36 q32) _ (fun i => q14 (q17.run (q24.run (q28.run (q33.run i)))) (q29 (q33.run i)) (q34 i))
        (@Transfer.Prog.models_empty q33.stage) q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q13.run
        (q17.run (q24.run (q28.run (q33.run i)))))) q40 (@Rep.reidx _ _ _ J _ q31 q33) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q23 _ (fun i => q25 (q28.run (q33.run i))) q52 (Rep.reidx
        (@Rep.reidx _ _ _ q23 q25 q26 q28) q33) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q27 _ (fun i => q29 (q33.run i)) q53 (Rep.reidx q30 q33) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I J q23 q27) _ q54 :); have q56 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type v) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr J q8) q46 q36) (ieval q23 q27) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q17.run (q24.run (q28.run (q33.run i)))))⟩, Prop⟩, q14 (q17.run (q24.run (q28.run (q33.run i)))) (q29 (q33.run i))⟩) (fun i => q25
        (q28.run (q33.run i)) (q29 (q33.run i))) q47 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q8 q36 (ieval q23 q27)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval q36
        (ieval q23 q27)) _ (fun i => q14 (q17.run (q24.run (q28.run (q33.run i)))) (q29 (q33.run i)) (q25 (q28.run (q33.run i)) (q29 (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q57 :); have q59 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2) _ _ q58 :); (Transfer.tr_arrow (q32 ∈ q36) (ieval q23 q27 ∈ q36) _ _ q51 q59 :) :); (Transfer.tr_all _ _ (fun j => j ∈ q36 → ieval q23 q27 ∈ q36) (fun i j => q14 (q17.run (q24.run (q28.run i))) (q29 i) j → q14
        (q17.run (q24.run (q28.run i))) (q29 i) (q25 (q28.run i) (q29 i))) q31 q61 :) :); (Transfer.tr_all _ _ (fun i => ∀ j ∈ ieval F i, ieval q23 i ∈ ieval F i) (fun i i_1 => ∀ (j : q2 (q13.run (q17.run (q24.run i)))), q14 (q17.run
        (q24.run i)) i_1 j → q14 (q17.run (q24.run i)) i_1 (q25 i i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q17) q24) q63 :) :); (@Transfer.tr_ex q17.stage (Arr I J) (fun i => q4 (q13.run (q17.run i)) → q2 (q13.run (q17.run i)))
        (fun f => ∀ (i : Obj.El I), ∀ j ∈ ieval F i, ieval f i ∈ ieval F i) (fun i f => ∀ (i_1 : q4 (q13.run (q17.run i))) (j : q2 (q13.run (q17.run i))), q14 (q17.run i) i_1 j → q14 (q17.run i) i_1 (f i_1)) q22 q65 :) :);
        have q68 := (Transfer.tr_all _ _ (fun x => ∃ f, ∀ (i : Obj.El I), ∀ j ∈ ieval F i, ieval f i ∈ ieval F i) (fun (i : Sample) (x : q2 (q13.run i)) => ∃ (f : q4 (q13.run i) → q2 (q13.run i)), ∀ (i_1 : q4 (q13.run i)) (j : q2
        (q13.run i)), q14 i i_1 j → q14 i i_1 (f i_1)) (Rep.reidx q3 q13) q67 :); have q71 := (fun (q69 : Sample) => @q0 (q2 (q13.run q69)) (q4 (q13.run q69)) (q14 q69) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q68 q71) :) :);
        (Transfer.discharge _ _ (Arr I (IPred J)) _ _ q12 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q75 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q77 :)
      exact Transfer.doneClose _ _ q79); rename_i qc1 qc0; clear I qc1 J qc0 p hp L this F e e'; intro J I F)
  classical
  intro x
  exact ⟨fun i => if h : ∃ j, F i j then h.choose else x, fun i j g => by
    dsimp; rw [dif_pos (show ∃ j, F i j from ⟨j,g⟩)]
    exact Exists.choose_spec _⟩

/-- The target type is not too big: internally it injects into a fixed Letter space. -/
def LetterSized (J : Obj) := Transfer.Prog.readProp ((_ : PUnit.{1}) × Type _) (fun ρ => Nonempty ((delta% ρ.2) ↪ Letter)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J)

theorem letterSized_of_finite {J : Obj} (h : HFinite J) : LetterSized J := by
  unfold LetterSized
  (suffices q0 : ∀ {J : Type u_1}, Finite J → Nonempty.{u_1 + 1} (J ↪ Letter) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q1 : Stage) => have q12 := (fun (q2 : Sample → Type u_1) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q11 := (fun (q5 : Reidx q1) (q6 : ∀ (i : Sample), Finite (q2 (q5.run i))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ J _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty (ρ.2 ↪ Letter)) _ _ q8 :); have q10 := (Transfer.finish _ _ q9 (fun
        (q7 : Sample) => q0 (q6 q7)) :); (Transfer.doneBase q5.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q12 :)
      exact Transfer.doneClose _ _ q14); clear J h; intro J h)
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨fun j => ⟨0,(e j).val⟩, fun j k g => e.injective (Fin.ext ?_)⟩
  exact eq_of_heq (Sigma.mk.inj g).2

/-- Selection principle using strong saturation and queue coverage together. -/
theorem squeeze {I : Obj.{u}} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    {J : Obj.{v}} (hj : LetterSized J) (p : I → J → Prop)
    (hp : Legal p) (h : ∀ i, ∃ j, p i j) :
    ∃ f : I ⟶ᵢ J, ∀ i, p i (f i) := by
  classical
  cases isEmpty_or_nonempty I
  · rename_i he
    have hn : ¬Nonempty I := not_nonempty_iff.mpr he
    obtain ⟨f⟩ : Nonempty (I ⟶ᵢ J) := by (suffices q0 : ∀ {I : Type u}, ¬Nonempty I → ∀ {J : Type v}, Nonempty (I → J) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q19 := fun (q1 : Stage) => have q17 := (fun (q2 : Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_not _ _ (Transfer.tr_nonempty _ _ q3) :); have q16 := (fun (q5 : Reidx q1)
                                               (q6 : ∀ (i : Sample), ¬Nonempty (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                               (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q15 := (fun (q8 : Sample → Type v) (q9 : Rep q5.stage J q8) =>
                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                                               have q14 := (Transfer.finish _ _ (Transfer.tr_nonempty (Arr I J) _ q12) (fun (q13 : Sample) => @q0 _ (q6 q13) (q8 q13)) :); (Transfer.doneBase q5.stage _ q14 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ q7 q15 :) :); (Transfer.dischargeProof _ _ _ hn _ q4 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q17 :)
                                             exact Transfer.doneClose _ _ q19); clear I hf hc J hj p hp h he hn; intro I hn J); exact ⟨fun i => (hn ⟨i⟩).elim⟩
    exact ⟨f,isEmptyElim⟩
  obtain ⟨x,-⟩ := h Classical.ofNonempty
  obtain ⟨r,surj⟩ : ∃ r : fixed Letter ⟶ᵢ J, ∀ y, ∃ x, r x = y := by
    unfold LetterSized at hj
    revert x
    (suffices q0 : ∀ {J : Type v}, Nonempty.{v + 1} (J ↪ Letter) → ∀ (x : J), ∃ (r : Letter → J), ∀ (y : J), ∃ (x : Letter), r x = y from (by
        set_option backward.isDefEq.respectTransparency false in
        let q14 := Arr (fixed Letter) J
        have q47 := fun (q1 : Stage) => have q45 := (fun (q2 : Sample → Type v) (q3 : Rep q1 J q2) => have q43 := (fun (q4 : Reidx q1) (q5 : ∀ (i : Sample), Nonempty (q2 (q4.run i) ↪ Letter)) => have q39 := (fun (q6 : Obj.El J)
          (q7 : Reidx q4.stage) (q8 : (i : Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Letter) _ (fun i => Letter)
          (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type Letter) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q4.run (q7.run i))) q10 (Rep.reidx
          (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q37 := (fun (q13 : Obj.El q14) (q15 : Reidx q7.stage) (q16 : (i : Sample) → Letter → q2 (q4.run (q7.run (q15.run i))))
          (q17 : Rep q15.stage q13 q16) => have q35 := (fun (q18 : Obj.El J) (q19 : Reidx q15.stage) (q20 : (i : Sample) → q2 (q4.run (q7.run (q15.run (q19.run i))))) (q21 : Rep q19.stage q18 q20) => have q33 := (fun (q22 : Obj.El
          (fixed Letter)) (q23 : Reidx q19.stage) (q24 : Sample → Letter) (q25 : Rep q23.stage q22 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Letter) _ (fun i => Letter)
          (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Letter) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q4.run (q7.run (q15.run (q19.run
          (q23.run i)))))) q26 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q19) q23) :); have q28 := (Rep.reidx (@Rep.reidx _ q14 _ q13 q16 q17 q19) q23 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q13 _ (fun i => q16 (q19.run (q23.run i))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed Letter) _ q22 _ q24 q29 q25 :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed Letter) J q13 q22) _ q30 :); (Transfer.tr_eq _ _ (ieval q13 q22) _ _ _ q31 (@Rep.reidx _ J _ q18 q20 q21 q23) :) :); (Transfer.tr_ex _ _ (fun x =>
          ieval q13 x = q18) (fun i x => q16 (q19.run i) x = q20 i) (@Transfer.tr_std q19.stage Type Letter) q33 :) :); (Transfer.tr_all _ _ (fun y => ∃ x, ieval q13 x = y) (fun i y => ∃ x, q16 i x = y) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q7) q15) q35 :) :); (@Transfer.tr_ex q7.stage q14 (fun i => Letter → q2 (q4.run (q7.run i))) (fun r => ∀ (y : Obj.El J), ∃ x, ieval r x = y) (fun i r => ∀ (y : q2 (q4.run
          (q7.run i))), ∃ x, r x = y) q12 q37 :) :); have q40 := (Transfer.tr_all _ _ (fun (x : Obj.El J) => ∃ (r : Obj.El q14), ∀ (y : Obj.El J), ∃ (x : Obj.El (fixed Letter)), ieval r x = y) (fun (i : Sample) (x : q2 (q4.run i)) =>
          ∃ (r : Letter → q2 (q4.run i)), ∀ (y : q2 (q4.run i)), ∃ (x : Letter), r x = y) (Rep.reidx q3 q4) q39 :); have q42 := (Transfer.finish _ _ q40 (fun (q41 : Sample) => q0 (q5 q41)) :); (Transfer.doneBase q4.stage _ q42 :) :);
          (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) q43 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q45 :)
        exact Transfer.doneClose _ _ q47); clear J hj p hp h; intro J hj)
    exact fun x => let ⟨e⟩ := hj; letI : Nonempty J := ⟨x⟩
                   ⟨_,(Function.leftInverse_invFun e.injective).surjective⟩
  have := testable_of_tiny hf hc
  obtain ⟨book,cov⟩ := shelf_cover
  obtain ⟨base⟩ : Nonempty ShelfGrid := by
    have g := horizonN_gt 0
    (suffices q0 : ∀ (capture : ℕ), 0 < capture → Nonempty (Fin capture × Fin capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q17 := fun (q1 : Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q15 := (fun (q2 : Sample → ℕ)
          (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1)
          (q8 : ∀ (i : Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin horizonN) _ (fun i => Fin (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (HFin horizonN) _ (fun i => Fin (q2 (q7.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage)
          (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ (Transfer.tr_nonempty ShelfGrid _ q11) (fun (q12 : Sample) => q0 _ (q8 q12)) :);
          (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ g _ q6 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
        exact Transfer.doneClose _ _ q17); clear g; intro capture g)
    exact ⟨⟨0,g⟩,⟨0,g⟩⟩
  have tryOne k : ∃ f : I ⟶ᵢ J, ∀ i j, p i (r (book k j)) → p i (f i) := by
    obtain ⟨f,g⟩ := partial_choose base (fun i j => p i (r (book k j))) (by exact fun I_1 => plot_fun fun J_1 r_1 x a => plot_fun fun J_2 r_2 x_1 a => Plot.app (Plot.app (hp J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                              (legal_ieval_const r_2 J_2) (plot_id J_2)))) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const (book k) J_2) ‹Plot x_1›)))
    obtain ⟨b,e⟩ := (show Legal (fun i => r (book k (f i))) by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (legal_ieval_const r J_1) (Plot.app (legal_ieval_const (book k) J_1) (Plot.app
      (legal_ieval_const f J_1) ‹Plot x›))).internal
    exact ⟨b,fun i j h => (congrFun e i) ▸ g i j h⟩
  choose get G using tryOne
  have more (a : Finset (ℕ → ℕ)) :
      ∃ f : I ⟶ᵢ J, ∀ i k, k ∈ a → p i (get k i) → p i (f i) := by
    induction a using Finset.induction_on with
    | empty => exact ⟨get id, by simp⟩
    | insert k _ _ ih =>
      obtain ⟨f,g⟩ := ih
      obtain ⟨b,e⟩ := (show Legal (fun i => if p i (get k i) then get k i else f i) by exact fun I_1 => plot_fun fun J_1 r x a => plot_ite (Plot.app (Plot.app (hp J_1) ‹Plot x›) (Plot.app (legal_ieval_const (get k) J_1) ‹Plot x›)) (Plot.app
                                                                                         (legal_ieval_const (get k) J_1) ‹Plot x›) (Plot.app (legal_ieval_const f J_1) ‹Plot x›)).internal
      refine ⟨b,fun i z m a => ?_⟩
      rw [← congrFun e i]
      split
      · assumption
      · rcases Finset.mem_insert.mp m with rfl|q
        · contradiction
        exact g _ _ q a
  by_contra! fail
  let P k := ppred fun i => ¬ p i (get k i)
  have e k i : i ∈ P k ↔ ¬ p i (get k i) := mem_ppred (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (legal_not J_1) (Plot.app (Plot.app (hp J_1) ‹Plot x›) (Plot.app (legal_ieval_const (get k) J_1) ‹Plot x›))) i
  obtain ⟨i,g⟩ := strong_sat hf hc P (fun a => by
    obtain ⟨f,w⟩ := more a
    obtain ⟨i,no⟩ := fail f
    exact ⟨i, fun k m => (e k i).mpr (no ∘ w i k m)⟩)
  obtain ⟨j,hj⟩ := h i
  obtain ⟨x,rfl⟩ := surj j
  obtain ⟨k,y,rfl⟩ := cov x
  exact (e k i).mp (g k) (G k i y hj)

/-- Each standard datum in one short book (for briefs). -/
theorem standard_book {α : Type u} [Nonempty α] (e : α ↪ Letter) :
    ∃ l : Hy (List α), (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × List α) × ℕ) (fun ρ => List.length (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × List α) (fun ρ => ℕ) (fixed ℕ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => List α) (fixed (List α)) Transfer.Prog.empty l) capacity)) ∧
      ∀ x : α, (Transfer.Prog.readProp ((_ : PUnit.{1}) × List α) (fun ρ => x ∈ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => List α) (fixed (List α)) Transfer.Prog.empty l)) := by
  let decode (b : Scroll) :=
    Function.invFun e (b.head?.getD (e Classical.ofNonempty))
  let j := Stage.bare Plane.Stage.first.next
  let l (s : Sample) := s.head.tape.flatten.map decode
  refine ⟨germ j l, ?_, ?_⟩
  · have := (test₂ (rep_germ j l) repr_capacity (fun l c => l.length ≤ c)).mpr
      (by
        filter_upwards [plane Plane.short] with w h
        simp only [l,List.length_map]
        exact (Plane.trim_prefix _ w.head).length_le.trans h)
    (suffices q0 : ∀ (capture : List α) (capture_1 : ℕ), List.length capture ≤ capture_1 → List.length capture ≤ capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q21 := fun (q1 : Stage) => have q19 := (fun (q2 : Sample → List α) (q3 : Rep q1 (germ j l) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => List α) (fixed (List α)) _ (germ j l) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 capacity q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q4 q6 q5 :);
          have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => List.length ρ.1.2 ≤ ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), List.length (q2 (q9.run i)) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _
          (fun ρ => List α) (fixed (List α)) _ (germ j l) _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun i => q4
          (q9.run i)) q11 (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => List.length ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : Sample) => q0 _ _ (q10 q14)) :);
          (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ this _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (List α)) q19 :)
        exact Transfer.doneClose _ _ q21); clear this; intro capture capture this); exact this
  intro x
  have := (test₂ (rep_germ j l) repr_capacity (fun l _ => x ∈ l)).mpr
    (by
      filter_upwards [plane (Plane.capture .first (fun _ => [e x]))] with w g
      exact List.mem_map.mpr ⟨_,g,Function.leftInverse_invFun e.injective x⟩)
  (suffices q0 : ∀ (capture : List α) (capture_1 : ℕ), x ∈ capture → x ∈ capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := fun (q1 : Stage) => have q19 := (fun (q2 : Sample → List α) (q3 : Rep q1 (germ j l) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => List α) (fixed (List α)) _ (germ j l) _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : Sample → ℕ) (q5 : Rep q1 capacity q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _
        (fun ρ => x ∈ ρ.1.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : Sample), x ∈ q2 (q9.run i)) => have q12 := (fun (q11 : Sample) => q0 _ (q4 (q9.run q11)) (q10 q11) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        List α) (fixed (List α)) _ (germ j l) _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => x ∈ ρ.2) _ _ q13 :); (Transfer.doneBase q9.stage _
        (Transfer.finish _ _ q14 q12) :) :); (Transfer.dischargeProof _ _ _ this _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) (List α)) q19 :)
      exact Transfer.doneClose _ _ q21); clear this; intro capture capture this); exact this

end OAI.NumberTheory.RankCircuits.NSA
