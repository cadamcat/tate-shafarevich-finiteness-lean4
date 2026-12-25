-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import OAI.NumberTheory.RankCircuits.NSA.Horizon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel
open Filter Transfer

universe u v

theorem test₂ {α : Type u} {β : Type v} {x : Hy α} {y : Hy β}
    {i j} {a : Sample → α} {b : Sample → β}
    (hx : Rep i x a) (hy : Rep j y b) (p : α → β → Prop) :
    (Prog.readProp ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => p (delta% (delta% ρ.1).2) (delta% ρ.2)) (Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (Prog.push PUnit.{1} (fun ρ => α)
      (fixed α) Prog.empty x) y)) ↔ ∀ᶠ w in full, p (a (trim i w)) (b (trim j w)) := by
  let r := Reidx.grow (Stage.le_joint_left i j)
  let s := Reidx.grow (Stage.le_joint_right i j)
  replace hx := hx.reidx r
  replace hy := hy.reidx s
  have h : Tr (i.joint j) (Prog.readProp ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => p (delta% (delta% ρ.1).2) (delta% ρ.2)) (Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β) (fixed β) (Prog.push PUnit.{1} (fun ρ => α) (fixed α) Prog.empty x) y))
    (fun t => p (a (r t)) (b (s t))) := by 
                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := Prog.models_push _ (fun ρ => α) (fixed α) _ x _ (fun i_1 => a (r.run i_1)) (@Prog.models_empty (Stage.joint i j)) hx
                                                                           have q2 := Prog.models_push _ (fun ρ => β) (fixed β) _ y _ (fun i => b (s.run i)) q1 hy
                                                                           exact Prog.tr_readProp _ (fun ρ => p ρ.1.2 ρ.2) _ _ q2)
  refine h.trans (eventually_congr ((r.eqv.and s.eqv).mono ?_))
  intro w e
  exact iff_of_eq (congrArg₂ p (congrArg a e.1) (congrArg b e.2))

theorem repr_idx : Rep .first idx Sample.idx := rep_germ ..

def scrolls (s : Plane.Sample) :=
  s.tape.flatten.map (List.take (max s.idx (horizonCount s.idx)))

def queue (j : Plane.Stage) : Hy (List (List Letter)) :=
  germ (.bare j) fun s => scrolls s.head

def capacity : ℕˢ := germ .first fun s => s.head.budget

theorem repr_queue (j : Plane.Stage) :
    Rep (.bare j) (queue j) (fun s => scrolls s.head) := rep_germ ..

theorem repr_capacity : Rep .first capacity (fun s => s.head.budget) := rep_germ ..

theorem capacity_large (n : ℕ) : std n ≤ capacity := by
  have h := repr_capacity
  have t : Tr .first (std n ≤ capacity) (fun i => n ≤ i.head.budget) := by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q1 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Prog.models_empty Stage.first) (@tr_std Stage.first ℕ n)
                                                                            have q2 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun s => s.head.budget) q1 h
                                                                            exact Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q2)
  exact t.mpr (plane (Plane.budget_ge fun _ => n))

theorem capacity_small (f : ℕ → ℕ) : (Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => f (delta% ρ.2)) (Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Prog.empty capacity) (fixed ℕ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q7 := fun (q1 : Stage) => have q6 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 capacity q2) => have q4 := (Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q2 (@Prog.models_empty q1) q3 :);
                                            have q5 := (Prog.fits _ (fun ρ => ℕ) (fun ρ => f ρ.2) _ (fixed ℕ) _ q4 (@tr_std q1 Type ℕ) :); (doneBase q1 _ q5 :) :); (dischargeFixed _ _ _ _ _ (@tr_std q1 Type ℕ) q6 :)
                                          exact doneClose _ _ q7))) ≤ idx := by
  have h := repr_capacity; have r := repr_idx
  have t : Tr .first ((Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => f (delta% ρ.2)) (Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Prog.empty capacity) (fixed ℕ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q7 := fun (q1 : Stage) => have q6 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 capacity q2) => have q4 := (Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q2 (@Prog.models_empty q1) q3 :);
                             have q5 := (Prog.fits _ (fun ρ => ℕ) (fun ρ => f ρ.2) _ (fixed ℕ) _ q4 (@tr_std q1 Type ℕ) :); (doneBase q1 _ q5 :) :); (dischargeFixed _ _ _ _ _ (@tr_std q1 Type ℕ) q6 :)
                           exact doneClose _ _ q7))) ≤ idx)
      (fun i => f i.head.budget ≤ i.idx) := by (set_option backward.isDefEq.respectTransparency false in
                                                have q7 := fun (q1 : Stage) => have q6 := (fun (q2 : Sample → ℕ) (q3 : Rep q1 capacity q2) => have q4 := (Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ q2
                                                  (@Prog.models_empty q1) q3 :); have q5 := (Prog.fits _ (fun ρ => ℕ) (fun ρ => f ρ.2) _ (fixed ℕ) _ q4 (@tr_std q1 Type ℕ) :); (doneBase q1 _ q5 :) :);
                                                  (dischargeFixed _ _ _ _ _ (@tr_std q1 Type ℕ) q6 :)
                                                have q8 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ capacity _ (fun s => s.head.budget) (@Prog.models_empty Stage.first) h
                                                let q9 := Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Prog.empty capacity
                                                have q10 := doneClose _ _ q7
                                                have q11 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => f ρ.2) q9 (fixed ℕ) q10) _ (fun i => f i.head.budget)
                                                  (@Prog.models_empty Stage.first) (Prog.rep_read _ _ _ _ _ (doneClose _ _ q7) _ q8)
                                                have q12 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ Sample.idx q11 r
                                                exact Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12)
  exact t.mpr (idx_ge _)

theorem queue_short (j : Plane.Stage) : (Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × ℕ) (fun ρ => List.length (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Prog.push ((_ : PUnit.{1}) × List (List Letter)) (fun ρ => ℕ) (fixed ℕ)
  (Prog.push PUnit.{1} (fun ρ => List (List Letter)) (fixed (List (List Letter))) Prog.empty (queue j)) capacity)) := by
  apply (test₂ (repr_queue j) repr_capacity (fun l c => l.length ≤ c)).mpr
  apply plane (p := fun s => (scrolls (Plane.trim j s)).length ≤ s.budget)
  filter_upwards [Plane.short] with s h
  simpa only [scrolls,List.length_map] using (Plane.trim_prefix j s).length_le.trans h

theorem queue_bound (j : Plane.Stage) :
    (Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × ℕ) (fun ρ => ∀ b ∈ (delta% (delta% ρ.1).2), List.length b ≤ (delta% ρ.2)) (Prog.push ((_ : PUnit.{1}) × List (List Letter)) (fun ρ => ℕ) (fixed ℕ)
      (Prog.push PUnit.{1} (fun ρ => List (List Letter)) (fixed (List (List Letter))) Prog.empty (queue j)) horizonN)) := by
  have r := repr_idx
  have t : Rep .first horizonN (fun i => max i.idx (horizonCount i.idx)) := by
    unfold horizonN; (set_option backward.isDefEq.respectTransparency false in
                      have qq1 := Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ Sample.idx (@Prog.models_empty Stage.first) r
                      exact Prog.rep_read _ _ _ _ _ horizonN._proof_1 _ qq1)
  apply (test₂ (repr_queue j) t (fun l h => ∀ b ∈ l, b.length ≤ h)).mpr
  exact .of_forall fun _ _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact List.length_take_le ..

theorem queue_mono {i j : Plane.Stage} (h : i ≤ j) :
    (Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × List (List Letter)) (fun ρ => (delta% (delta% ρ.1).2) <+: (delta% ρ.2)) (Prog.push ((_ : PUnit.{1}) × List (List Letter)) (fun ρ => List (List Letter)) (fixed (List
      (List Letter))) (Prog.push PUnit.{1} (fun ρ => List (List Letter)) (fixed (List (List Letter))) Prog.empty (queue i)) (queue j))) := by
  apply (test₂ (repr_queue i) (repr_queue j) (· <+: ·)).mpr
  apply plane (p := fun s => scrolls (Plane.trim i s) <+: scrolls (Plane.trim j s))
  filter_upwards [Plane.Stage.le_iff.mp h] with s hs
  rw [← Plane.trim_trim hs]
  exact (Plane.trim_prefix ..).map _

theorem queue_hits (x : Hy Letter) : ∃ j, (Prog.readProp ((_ : (_ : PUnit.{1}) × List (List Letter)) × Letter) (fun ρ => (delta% ρ.2) ∈ List.flatten (delta% (delta% ρ.1).2)) (Prog.push ((_ : PUnit.{1}) × List (List Letter)) (fun ρ =>
  Letter) (fixed Letter) (Prog.push PUnit.{1} (fun ρ => List (List Letter)) (fixed (List (List Letter))) Prog.empty (queue j)) x)) := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  let ask (s : Plane.Sample) :=
    (List.range (max s.idx (horizonCount s.idx))).map fun z => a ⟨s,z⟩
  refine ⟨j.horizon.next, ?_⟩
  have p := (test₂ h (repr_queue j.horizon.next) (fun x l => x ∈ l.flatten)).mpr (by
    filter_upwards [plane (Plane.capture j.horizon ask), j.small] with w hw hz
    refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hw, ?_⟩
    rw [List.take_of_length_le]
    · exact List.mem_map_of_mem (List.mem_range.mpr hz)
    · simp only [ask,List.length_map,List.length_range]
      exact le_rfl)
  (suffices qqq0 : ∀ (x : Letter) (capture : List (List Letter)), x ∈ List.flatten capture → x ∈ List.flatten capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq21 := fun (qq1 : Stage) => have qq19 := (fun (qq2 : Sample → Letter) (qq3 : Rep qq1 x qq2) => have qq6 := (Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ x _ qq2 (@Prog.models_empty qq1) qq3 :); have qq17 := (fun
        (qq4 : Sample → List (List Letter)) (qq5 : Rep qq1 (queue (Plane.Stage.next j.horizon)) qq4) => have qq7 := (Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _ (queue
        (Plane.Stage.next j.horizon)) _ qq4 qq6 qq5 :); have qq8 := (Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ List.flatten ρ.2) _ _ qq7 :); have qq16 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : Sample), qq2 (qq9.run i) ∈ List.flatten (qq4
        (qq9.run i))) => have qq11 := (Prog.models_push _ (fun ρ => List (List Letter)) (fixed (List (List Letter))) _ (queue (Plane.Stage.next j.horizon)) _ (fun i => qq4 (qq9.run i)) (@Prog.models_empty qq9.stage) (Rep.reidx qq5 qq9) :);
        have qq12 := (Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ x _ (fun i => qq2 (qq9.run i)) qq11 (Rep.reidx qq3 qq9) :); have qq13 := (Prog.tr_readProp _ (fun ρ => ρ.2 ∈ List.flatten ρ.1.2) _ _ qq12 :);
        have qq15 := (finish _ _ qq13 (fun (qq14 : Sample) => qqq0 _ _ (qq10 qq14)) :); (doneBase qq9.stage _ qq15 :) :); (dischargeProof _ _ _ p _ qq8 qq16 :) :); (dischargeFixed _ _ _ _ _ (@tr_std qq1 Type (List
        (List Letter))) qq17 :) :); (dischargeFixed _ _ _ _ _ (@tr_std qq1 Type Letter) qq19 :)
      exact doneClose _ _ qq21); clear x h p; intro x capture p); exact p

end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
