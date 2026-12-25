-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Square.HPrime
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Lens.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth

set_option synthInstance.maxSize 4096

/-- Arc fitting a shell for p. -/
def SliceOK (p : HPrime) (a b : ℝˢ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ a*p.num

def share (p : HPrime) (a b : ℝˢ) := hlog (b/a) / p.log

namespace SliceOK
variable {p : HPrime} {a b c : ℝˢ}

theorem pos (r : SliceOK p a b) : 0 < b := r.1.trans_le r.2.1

theorem left (r : SliceOK p a c) (e : a ≤ b) (f : b ≤ c) : SliceOK p a b :=
  ⟨r.1,e,f.trans r.2.2⟩

theorem right (r : SliceOK p a c) (e : a ≤ b) (f : b ≤ c) : SliceOK p b c :=
  ⟨r.1.trans_le e,f,r.2.2.trans (mul_le_mul_of_nonneg_right e p.num_pos.le)⟩

theorem shell (p : HPrime) (h : 0 < a) : SliceOK p a (a*p.num) := by
  exact ⟨h, le_mul_of_one_le_right h.le (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             let q4 := Tropic.Step.one q3
                                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                               (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 0 (Tropic.Op.sub q3 q4 (HPrime.num p)) 13 rfl rfl
                                             have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                               (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 1 (HPrime.num p) 13 rfl rfl
                                             have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                               (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 2 q4 13 rfl rfl
                                             have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 q4 (HPrime.num p))
                                             have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q4 _ q8 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                                               (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                             have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                             have q16 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                               (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 4 (Tropic.Op.sub q3 2 (HPrime.num p)) 13 rfl rfl
                                             have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (HPrime.num p))) (Tropic.Op.leSub q3 2 (HPrime.num p)) (HPrime.num_two_le p)
                                             have q21 := fun (q1 : ¬1 ≤ HPrime.num p) => have q14 := (fun (q12 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 (HPrime.num p))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 _)
                                               (@Tropic.Step.sign_cover q3 _ q12)) :); have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 (Classical.byContradiction q14) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                               (Nat.pow 13 0)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q4 _ q11) _ q18 :); (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h =>
                                                                                                                          HPrime.num p) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2
                                                                                                  (HPrime.num p))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1)
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q19 0 (@Tropic.checked q3 _ _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
                                             exact Classical.byContradiction q21)), le_rfl⟩

theorem compl (r : SliceOK p a b) : SliceOK p b (a*p.num) :=
  (shell p r.1).right r.2.1 r.2.2

theorem mul (r : SliceOK p a b) (h : 0 < c) : SliceOK p (a*c) (b*c) :=
  ⟨mul_pos r.1 h,mul_le_mul_of_nonneg_right r.2.1 h.le,by
    rw [mul_right_comm a]; exact mul_le_mul_of_nonneg_right r.2.2 h.le⟩

theorem share_nonneg (r : SliceOK p a b) : 0 ≤ share p a b := by
  have h := (one_le_div r.1).mpr r.2.1
  refine div_nonneg ?_ p.log_pos.le
  (suffices q0 : ∀ {x6 : ℝ}, ∀ {x7 : ℝ}, (@LE.le ℝ Real.partialOrder.toLE (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toOne)) (@HDiv.hDiv ℝ ℝ ℝ
     (@instHDiv ℝ Real.instField.toDivisionRing.toDivInvMonoid.toDiv) x6 x7)) → @LE.le ℝ Real.partialOrder.toLE (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)) (Real.log (x6 / x7)) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q8 := @instDivHy._proof_1 ℝ Real.instField.toDivisionRing.toDivInvMonoid.toDiv b a
      have q16 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv b a
      have q30 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q28 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 b q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q9 q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b / a) _ (fun i => q2 i / q5 i) q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q10) :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q25 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), 1 ≤ q2 (q13.run i) / q5 (q13.run i)) => have q15 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q2 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q5 (q13.run i)) q17 (Rep.reidx q6 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (b / a) _ (fun i => q2 (q13.run i) / q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q18) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (b / a)) _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (b / a)) _ (fun i => Real.log (q2 (q13.run i) / q5 (q13.run i))) q15 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
        have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q14 q23)) :); (Transfer.doneBase q13.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :)
      exact Transfer.doneClose _ _ q30); clear a b share_nonneg r h; intro b a h)
  exact Real.log_nonneg h

theorem add (r : SliceOK p a c) (h : 0 < b) :
    share p a b + share p b c = share p a c := by
  have ha := r.1
  have hc := r.pos
  unfold share
  rw [← add_div]
  congr 1
  (suffices q0 : ∀ {x9 : ℝ}, (0 < x9) → ∀ {x11 : ℝ}, (0 < x11) → ∀ {x13 : ℝ}, (0 < x13) → @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (Real.log (x9 / x11)) (Real.log (x13 / x9))) (Real.log (x13 / x11)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q24 := @instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd (hlog (b / a)) (hlog (c / b))
      have q25 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv b a
      have q31 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv c b
      have q37 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv c a
      have q55 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q53 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 b q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q52 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q50 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage a q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q49 := (fun
        (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), 0 < q10 (q15.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.tr_std q15.stage ℝ 0) :); have q47 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q15.stage c q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ q17 q19 q18 :);
        have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q46 := (fun (q22 : Reidx q15.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 < q17 (q22.run i)) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ b _ (fun i => q2 (q8.run (q15.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q10
        (q15.run (q22.run i))) q26 (Rep.reidx (Rep.reidx q11 q15) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b / a) _ (fun i => q2 (q8.run (q15.run (q22.run i))) / q10 (q15.run (q22.run i)))
        (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (b / a)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (hlog (b / a)) _ (fun i => Real.log (q2 (q8.run (q15.run (q22.run i))) / q10 (q15.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ (fun i => q17
        (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q2 (q8.run (q15.run (q22.run i)))) q32 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q22) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (c / b) _ (fun i => q17 (q22.run i) / q2 (q8.run (q15.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q33) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (c / b)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (c / b)) _ (fun i => Real.log (q17
        (q22.run i) / q2 (q8.run (q15.run (q22.run i))))) q30 q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q10 (q15.run (q22.run i))) q32 (Rep.reidx (Rep.reidx q11 q15) q22) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (c / a) _ (fun i => q17 (q22.run i) / q10 (q15.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q38) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (c / a)) _ q39 :); have q41 := (Transfer.tr_eq _ _ _ (hlog (c / a)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q36) q40 :); have q44 := (fun (q42 : ShelfModel.Sample) =>
        q0 (q9 (q15.run (q22.run q42))) (q16 (q22.run q42)) (q23 q42) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.dischargeProof _ _ _ hc _ q21 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℝ) q47 :) :); (Transfer.dischargeProof _ _ _ ha _ q14 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q50 :) :); (Transfer.dischargeProof _ _ _ h _ q7 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q53 :)
      exact Transfer.doneClose _ _ q55); clear a b c add r h ha hc; intro b h a ha c hc)
  rw [Real.log_div h.ne' ha.ne',Real.log_div hc.ne' h.ne',Real.log_div hc.ne' ha.ne']
  ring

theorem share_shell (p : HPrime) (h : 0 < a) : share p a (a*p.num) = 1 := by
  unfold share
  rw [mul_div_cancel_left₀ _ h.ne']
  exact div_self p.log_pos.ne'

theorem share_le (r : SliceOK p a b) : share p a b ≤ 1 := by
  rw [← share_shell p r.1, ← (shell p r.1).add r.pos]
  exact le_add_of_nonneg_right r.compl.share_nonneg

end SliceOK

theorem slide (p : HPrime) {a b : ℝˢ} (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℤˢ, 0 < p.num ^ k ∧ a*p.num^k ≤ b ∧ b ≤ a*p.num^k*p.num := by
  have q : 1 < p.num := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Step.one q3
                            have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HPrime.num p) q4) fun h => q4) (Tropic.fork q3 2 (fun h => HPrime.num p) (Tropic.fork q3 3
                              (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 0 (Tropic.Op.sub q3 (HPrime.num p) q4) 13 rfl rfl
                            have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HPrime.num p) q4) fun h => q4) (Tropic.fork q3 2 (fun h => HPrime.num p) (Tropic.fork q3 3
                              (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 1 q4 13 rfl rfl
                            have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HPrime.num p) q4) fun h => q4) (Tropic.fork q3 2 (fun h => HPrime.num p) (Tropic.fork q3 3
                              (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 2 (HPrime.num p) 13 rfl rfl
                            have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 (HPrime.num p) q4)
                            have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q4 _ q7 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                              (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                            have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                            have q15 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HPrime.num p) q4) fun h => q4) (Tropic.fork q3 2 (fun h => HPrime.num p) (Tropic.fork q3 3
                              (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 4 (Tropic.Op.sub q3 2 (HPrime.num p)) 13 rfl rfl
                            have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (HPrime.num p))) (Tropic.Op.leSub q3 2 (HPrime.num p)) (HPrime.num_two_le p)
                            have q19 := fun (q1 : ¬1 < HPrime.num p) => have q13 := (fun (q12 : ¬Tropic.Op.le q3 (HPrime.num p) q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q4 _) q12) :); have q14 := (@Iff.mp _ (Tropic.Good q3 true true
                              (Tropic.Op.sub q3 (HPrime.num p) q4)) (Tropic.Op.leSub q3 (HPrime.num p) q4) (Classical.byContradiction q13) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                              (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                              (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HPrime.num p) q4) fun h => q4) (Tropic.fork q3 2 (fun h => HPrime.num p) (Tropic.fork q3 3 (fun h => 2)
                                 fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 13 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q11 _ q17) 0 (@Tropic.checked q3 _ _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
                            exact Classical.byContradiction q19)
  (suffices qqq0 : ∀ (x7 : Nat.Primes), (@LT.lt ℝ _ 1 (Nat.cast x7.val)) → ∀ {x9 : ℝ}, (0 < x9) → ∀ {x11 : ℝ}, (0 < x11) → @Exists ℤ (fun (k : ℤ) => @And (@LT.lt ℝ _ 0 (Nat.cast x7.val ^ k))
     (x9 * Nat.cast x7.val ^ k ≤ x11 ∧ x11 ≤ x9 * Nat.cast x7.val ^ k * Nat.cast x7.val)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed ℝ
      have qq6 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have qq72 := fun (qq1 : ShelfModel.Stage) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ 1) :); have qq70 := (fun
        (qq2 : ShelfModel.Sample → Nat.Primes) (qq3 : Rep qq1 p qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _
        (HPrime.nat._proof_1 p) _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (qq2 i).val) (@Transfer.Prog.models_empty qq1) qq8 :); have qq10 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) qq4 _ (HPrime.num p) _ (fun i => Nat.cast (qq2 i).val) qq5 (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ qq9) :); have qq11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq10 :); have qq69 := (fun
        (qq12 : Reidx qq1) (qq13 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 1 (Nat.cast (qq2 (qq12.run i)).val)) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq12.stage)
        (@Transfer.tr_std qq12.stage ℝ 0) :); have qq67 := (fun (qq14 : ShelfModel.Sample → ℝ) (qq15 : Rep qq12.stage a qq14) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ a _ qq14 qq16 qq15 :);
        have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq17 :); have qq66 := (fun (qq19 : Reidx qq12.stage) (qq20 : ∀ (i : ShelfModel.Sample), 0 < qq14 (qq19.run i)) => have qq23 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) qq4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq19.stage) (@Transfer.tr_std qq19.stage ℝ 0) :); have qq64 := (fun (qq21 : ShelfModel.Sample → ℝ) (qq22 : Rep qq19.stage b qq21) =>
        have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ b _ qq21 qq23 qq22 :); have qq25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq24 :); have qq63 := (fun (qq26 : Reidx qq19.stage)
        (qq27 : ∀ (i : ShelfModel.Sample), 0 < qq21 (qq26.run i)) => have qq34 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq12) qq19) qq26 :);
        have qq57 : (∀ (qq28 : Obj.El (fixed ℤ)) (qq29 : Reidx qq26.stage) (qq30 : ShelfModel.Sample → ℤ), Rep qq29.stage (α := fun (i : ShelfModel.Sample) => ℤ) qq28 qq30 → Transfer.Tr qq29.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) < ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
          (ρ : (_ : Unit) × ℝ) => ℝ) qq4 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) qq4 Transfer.Prog.empty (OfNat.ofNat (nat_lit 0))) (HPrime.num p ^ qq28)) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun
          (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) qq4
          (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) qq4 Transfer.Prog.empty (a * HPrime.num p ^ qq28)) b) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) qq4 (Transfer.Prog.push Unit (fun (ρ : Unit) =>
          ℝ) qq4 Transfer.Prog.empty b) (a * HPrime.num p ^ qq28 * HPrime.num p))) fun (i : ShelfModel.Sample) => LT.lt (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (OfNat.ofNat (nat_lit 0))) (HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun (p : ℕ) => Nat.Prime p)))
          (qq30 i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (OfNat.ofNat (nat_lit 0))) (HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run
          (qq19.run (qq26.run (qq29.run i))))).val (p := fun (p : ℕ) => Nat.Prime p))) (qq30 i))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (qq14 (qq19.run (qq26.run (qq29.run i))) * HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun (p : ℕ) =>
          Nat.Prime p))) (qq30 i))) (qq21 (qq26.run (qq29.run i))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (qq14 (qq19.run (qq26.run
          (qq29.run i))) * HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun (p : ℕ) => Nat.Prime p))) (qq30 i))) (qq21 (qq26.run (qq29.run i)))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun
          (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (qq21 (qq26.run (qq29.run i)))) (qq14 (qq19.run (qq26.run
          (qq29.run i))) * HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun (p : ℕ) => Nat.Prime p))) (qq30 i) * Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun
          (p : ℕ) => Nat.Prime p))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (qq21 (qq26.run (qq29.run i)))) (qq14 (qq19.run (qq26.run
          (qq29.run i))) * HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun (p : ℕ) => Nat.Prime p))) (qq30 i) * Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val (p := fun
          (p : ℕ) => Nat.Prime p)))) : ℝ) :) := (fun (qq28 : Obj.El (fixed ℤ)) (qq29 : Reidx qq26.stage) (qq30 : ShelfModel.Sample → ℤ) (qq31 : Rep qq29.stage qq28 qq30) => have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 0 _
        (fun i => 0) (@Transfer.Prog.models_empty qq29.stage) (@Transfer.tr_std qq29.stage ℝ 0) :); have qq33 := (@instPowHy._proof_1 ℝ ℤ ZPow.toPow (HPrime.num p) qq28 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx qq34 qq29) :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _
        (HPrime.nat._proof_1 p) _ qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val)
        (@Transfer.Prog.models_empty qq29.stage) qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (HPrime.num p) _ (fun i => Nat.cast (qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val)
        (@Transfer.Prog.models_empty qq29.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ qq37) :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq28 _ qq30 qq38 qq31 :); let qq40 := (HPrime.num p ^ qq28 :);
        have qq41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq40 _ ((fun i => Nat.cast (qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val ^ qq30 i : (ShelfModel.Sample → ℝ)) :) qq32
        (Transfer.Prog.rep_read _ _ _ _ _ qq33 _ qq39) :); have qq42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq41 :); have qq43 := (Rep.reidx (Rep.reidx (Rep.reidx qq15 qq19) qq26) qq29 :);
        have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ a _ (fun i => qq14 (qq19.run (qq26.run (qq29.run i)))) (@Transfer.Prog.models_empty qq29.stage) qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) qq4 _ qq40 _ ((fun i => Nat.cast (qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val ^ qq30 i : (ShelfModel.Sample → ℝ)) :) qq44 (Transfer.Prog.rep_read _ _ _ _ _ qq33 _ qq39) :);
        have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul a qq40) _ qq45 :); let qq47 := (a * qq40 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq47 _ (fun i => qq14 (qq19.run (qq26.run
        (qq29.run i))) * Nat.cast (qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val ^ qq30 i :) (@Transfer.Prog.models_empty qq29.stage) qq46 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ b _ (fun i => qq21
        (qq26.run (qq29.run i))) qq48 (Rep.reidx (Rep.reidx qq22 qq26) qq29) :); have qq50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ b _ (fun i => qq21
        (qq26.run (qq29.run i))) (@Transfer.Prog.models_empty qq29.stage) (Rep.reidx (Rep.reidx qq22 qq26) qq29) :); have qq52 := (@instMulHy._proof_1 ℝ Real.instMul qq47 (HPrime.num p) :);
        have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ qq52 _ (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ qq48 (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ qq37)) :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _
        (qq47 * HPrime.num p) _ (fun i => qq14 (qq19.run (qq26.run (qq29.run i))) * Nat.cast (qq2 (qq12.run (qq19.run (qq26.run (qq29.run i))))).val ^ qq30 i * Nat.cast (qq2 (qq12.run (qq19.run (qq26.run
        (qq29.run i))))).val :) qq51 qq53 :); have qq55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq54 :); (Transfer.tr_and _ _ _ _ qq42 (Transfer.tr_and _ _ _ _ qq50 qq55) :) :); have qq58 := (Transfer.tr_ex _ _ ((fun k =>
        0 < HPrime.num p ^ k ∧ a * HPrime.num p ^ k ≤ b ∧ b ≤ a * HPrime.num p ^ k * HPrime.num p : (Obj.El (fixed ℤ) → Prop)) :) (fun (i : ShelfModel.Sample) (k : ℤ) => OfNat.ofNat (nat_lit 0) < HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run
        (qq19.run (qq26.run i)))).val (p := fun (p : ℕ) => Nat.Prime p))) k ∧ qq14 (qq19.run (qq26.run i)) * HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run i)))).val (p := fun (p : ℕ) => Nat.Prime p))) k ≤ qq21
        (qq26.run i) ∧ qq21 (qq26.run i) ≤ qq14 (qq19.run (qq26.run i)) * HPow.hPow (α := ℝ) (Nat.cast ((qq2 (qq12.run (qq19.run (qq26.run i)))).val (p := fun (p : ℕ) => Nat.Prime p))) k * Nat.cast ((qq2 (qq12.run (qq19.run
        (qq26.run i)))).val (p := fun (p : ℕ) => Nat.Prime p))) (@Transfer.tr_std qq26.stage Type ℤ) qq57 :); have qq61 := (fun (qq59 : ShelfModel.Sample) => qqq0 _ (qq13 (qq19.run (qq26.run qq59))) (qq20 (qq26.run qq59)) (qq27 qq59) :);
        (Transfer.doneBase qq26.stage _ (Transfer.finish _ _ qq58 qq61) :) :); (Transfer.dischargeProof _ _ _ hb _ qq25 qq63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq19.stage Type ℝ) qq64 :) :);
        (Transfer.dischargeProof _ _ _ ha _ qq18 qq66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12.stage Type ℝ) qq67 :) :); (Transfer.dischargeProof _ _ _ q _ qq11 qq69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Nat.Primes) qq70 :)
      exact Transfer.doneClose _ _ qq72); clear p a b ha hb q; intro p q a ha b hb)
  obtain ⟨k,l,u⟩ := exists_mem_Ico_zpow (div_pos hb ha) q
  refine ⟨k,by positivity,(le_div_iff₀' ha).mp l,?_⟩
  rw [zpow_add_one₀ (by positivity)] at u
  rw [mul_assoc]; exact (div_le_iff₀' ha).mp u.le

variable {G g : Scale}

set_option maxHeartbeats 4000000 in
/-- A subadditive cost majorized on short arcs. -/
lemma spiral {p : HPrime} (num : g.Mod p.num) (gg : g ≤ G)
    {f : ℝˢ → ℝˢ → G.R} (lf : Legal f) {slope : ℝˢ} (m : G.Mod slope)
    (subadd : ∀ a b c, SliceOK p a c → a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
    (short : ∀ a b, SliceOK p a b → b ≤ 2*a →
      (f a b).val ≤ₐ[g.v] slope * share p a b)
    {a b : ℝˢ} (r : SliceOK p a b) :
    (f a b).val ≤ₐ[g.v] slope * share p a b := by

  let s x y := min 1 (max 0 (share p x y))
  have se {x y} (h : SliceOK p x y) : s x y = share p x y := by
    unfold s; rw [max_eq_right h.share_nonneg, min_eq_right h.share_le]
  have ms (x y) : G.Mod (slope * s x y) := m.mul (by unfold s; (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := max 0 (share p x y)
                                                                let q3 := min 1 q2
                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                let q7 := Tropic.Step.one q6
                                                                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                let q11 := Tropic.Step.two q6
                                                                let q12 := Tropic.Op.sub q6 q7 q3
                                                                let q13 := Tropic.Step.zero q6
                                                                let q14 := Tropic.Op.sub q6 q2 q3
                                                                let q15 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => q12)) (Tropic.fork q6 4
                                                                  (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q2 q13) fun h => q13) (Tropic.fork q6 5 (fun h => q2) fun h => q14)) }
                                                                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl)
                                                                  (Tropic.Op.subRow q6 q7 q3)
                                                                have q17 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 3 _ 15 rfl rfl) q13 _
                                                                  (@Tropic.spot_intro q6 q15 4 q13 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 q15 5 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q13))) _ (@Tropic.Lin.rzPlus q6 q15 _
                                                                  (Tropic.Lin.rzNeg _ _ _ q16) _ (@Tropic.Lin.radd q6 q15 q14 _ (@Tropic.spot_intro q6 q15 6 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) q2 _
                                                                  (@Tropic.spot_intro q6 q15 5 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)))
                                                                have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q13)
                                                                have q30 := Tropic.Lin.ofGood q6 q15 true q12 false q13 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q6 q15 4 q13 15 rfl rfl) q29
                                                                have q31 := Tropic.Lin.plus q6 q15 true q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                  (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.ofZero _ _ true q12 _ q28) (Tropic.Pack.spot
                                                                  (Nat.pow 15 4)) q30
                                                                have q36 := Tropic.spot_intro q6 q15 3 (Tropic.Op.sub q6 q2 q13) 15 rfl rfl
                                                                have q37 := Tropic.Lin.ofGood _ _ true q12 false _ _ q36 (Tropic.Op.maxX q6 q13 (share p x y))
                                                                have q47 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                have q49 := fun (q1 : ¬Scale.Mod G q3) => have q20 := (fun (q18 : Tropic.Cmp q6 q11 q3 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q15 _ _ q7 _
                                                                  (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q6 q15 _ q11 q3 _
                                                                  (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl) q18 (@Tropic.Step.cmp_z q6 _ q3 q7 q1) (@Tropic.Mag.twoMark q6 _))
                                                                  (@Tropic.checked q6 q15 _ 15 rfl rfl)) :); have q21 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl) q20 :); have q25 := (fun
                                                                  (q10 : ¬Tropic.Cmp q6 q11 q3 q12) => have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 2 q12 15 rfl rfl) q10 :);
                                                                  have q23 := (Tropic.Lin.plus q6 q15 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q21 (Tropic.Pack.spot (Nat.pow 15 2)) q22 :);
                                                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0 (@Tropic.checked q6 q15 _ 15 rfl rfl)
                                                                  (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q15 2 q12 15 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                                  have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :); have q34 := (Tropic.Step.of_zero _ q14 true
                                                                  (Tropic.Op.minComp _ _ _ q33) :); have q35 := (Tropic.Lin.ofGood q6 q15 true q12 true q14 (Tropic.Pack.spot (Nat.pow 15 6))
                                                                  (Tropic.spot_intro q6 q15 6 q14 15 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q37 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 15 6))) q35 :); have q43 := (fun (q40 : Tropic.Good q6 true true q12) => have q41 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.minX q6 q7 q2) q40 :);
                                                                  (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) q41 :) :); have q45 := (fun (q27 : ¬Tropic.Cmp q6 q11 q12 q7) =>
                                                                  have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl) q27 :); have q39 := (Tropic.Lin.plus q6 q15 true q12 (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 15 0))) q32 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q38 :);
                                                                  (Tropic.Lin.finish q6 q15 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q15 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q39) 0
                                                                  (@Tropic.checked q6 q15 _ 15 rfl rfl) q43 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q12 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl) (Classical.byContradiction q45) q33 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q6 q15 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q26 _ q46) q47 :); (Tropic.Mag.finish _ _ q48 :)
                                                                exact Classical.byContradiction q49))
  let F x y := f x y - G.res (slope * s x y)
  have e {x y} (h : SliceOK p x y) :
      (F x y).val =ₐ[g.v] (f x y).val - slope * share p x y := by
    rw [← se h]
    unfold F
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := slope * s x y
     let q3 := Scale.R.val (f x y - Scale.res G q2)
     let q4 := Scale.R.val (f x y) - q2
     have q5 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (ms x y)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     let q9 := Scale.R.val (Scale.res G q2)
     let q10 := q2 - q9
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q10) (@Iff.refl _) q5
     let q13 := Tropic.Step.two q7
     let q14 := q3 - q4
     let q15 := Tropic.Step.cost q7 (Scale.v g)
     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q17 := Tropic.Op.sub q7 2 (Scale.v g)
     let q18 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q8) fun h => Scale.v g)) (Tropic.fork q7 3 (fun h => q10) (Tropic.fork q7 4 (fun h =>
                                        q14) fun h => Scale.R.val (f x y) - q9))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q9) (Tropic.fork q7 7 (fun h => Scale.R.val (f x y)) fun h => q4)) (Tropic.fork q7 9 (fun h => q2)
       (Tropic.fork q7 10 (fun h => 2) fun h => q17))) }
     have q19 := Tropic.spot_intro q7 q18 5 (Scale.R.val (f x y) - q9) 15 rfl rfl
     have q20 := Tropic.spot_intro q7 q18 7 (Scale.R.val (f x y)) 15 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 6 q9 15 rfl rfl) _ _ q20 (Tropic.Op.subRow q7 (Scale.R.val (f x y)) q9)
     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 8 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 9 q2 15 rfl rfl) _ _ q20 (Tropic.Op.subRow q7 (Scale.R.val (f x y)) q2)
     have q23 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q22)
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 q14 _ (@Tropic.spot_intro q7 q18 4 q14 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 8 q4 15 rfl rfl) _ _ q19 (@Tropic.Op.subRow q7 _ q4)) _ (@Tropic.Lin.rzNeg q7 q18 _
       (@Tropic.Lin.radd q7 q18 q10 _ (@Tropic.spot_intro q7 q18 3 q10 15 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 6 q9 15 rfl rfl) q2 _ (Tropic.spot_intro q7 q18 9 q2 15 rfl rfl) (@Tropic.Op.subRow q7 q2 q9)))
     have q25 := Tropic.Lin.ofZero _ _ false q14 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl)
     have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
     have q36 := Tropic.spot_intro q7 q18 2 (Scale.v g) 15 rfl rfl
     have q40 := fun (q38 : Tropic.Good q7 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
     have q49 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 10 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 11 q17 15 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q7 q18 10 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q50 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 2 (Scale.v g)) (Scale.two_le g)
     have q51 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q18 11 q17 15 rfl rfl) q50
     have q54 := fun (q48 : ¬Tropic.Promo q7 true q8 (Scale.v g)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q48) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 11))) q51 :); (Tropic.Lin.finish q7 q18 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 1 (@Tropic.checked q7 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
     have q56 := Tropic.Step.cmp_link _ q13 _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q11)
     have q57 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) gg q56 (Tropic.Mag.rootMark q7 (Scale.v G))
     have q62 := fun (q1 : ¬AlmostEq (Scale.v g) q3 q4) => have q29 := (fun (q28 : ¬Tropic.Cmp q7 (Scale.v g) q8 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
       (Tropic.Step.cmp_z _ _ _ _ q11) :); have q32 := (fun (q12 : ¬Tropic.Cmp q7 q13 q14 q10) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 3 q10 15 rfl rfl) q12 :);
       have q27 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 15 3)) q26 :); (Tropic.Lin.finish q7 q18 false q14 false (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q7 _ 4 q14 15 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
       (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 9))))))) (Tropic.Pack.spot (Nat.pow 15 3))) q27 0 (@Tropic.checked q7 q18 _ 15 rfl rfl) q30 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30 :);
       have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q14 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q10 15 rfl rfl) (Classical.byContradiction q32) q30 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q46 := (fun
       (q37 : Tropic.Cmp q7 q13 q15 q8) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) q37 q40 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
       have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q7 q18 _ 15 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q14 15 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q11) q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q18 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) q11 q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q7 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
       have q47 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _
       (Tropic.Mag.plus _ _ _ _ q47 _ q57) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ q58 (@Tropic.checked q7 q18 _ 15 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q18 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q14 15 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q11) q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q11 q33 _ (Tropic.Mag.plus _ _ _ _ q60 _ q44) (@Tropic.checked q7 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
     exact Classical.byContradiction q62)
  have rr {x y : ℝˢ} (hx : 1 ≤ x) (xy : x ≤ y) (hy : y ≤ b/a) :
      a ≤ a*x ∧ a*x ≤ a*y ∧ a*y ≤ b :=
    ⟨le_mul_of_one_le_right r.1.le hx, mul_le_mul_of_nonneg_left xy r.1.le,
      (le_div_iff₀' r.1).mp hy⟩
  have hb := (one_le_div r.1).mpr r.2.1
  have mb : g.Mod (b/a - 1) := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := b / a - 1
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q11 := Tropic.Op.sub q5 2 (HPrime.num p)
     let q12 := Tropic.Op.sub q5 (b / a) (HPrime.num p)
     let q13 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => HPrime.num p) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
       Tropic.Op.sub q5 q6 (b / a)) fun h => b / a) (Tropic.fork q5 6 (fun h => q12) fun h => 2)) }
     have q14 := Tropic.spot_intro q5 q13 4 (Tropic.Op.sub q5 q6 (b / a)) 17 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 5 (b / a) 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) (Tropic.Op.subRow q5 q6 (b / a))
     have q16 := Tropic.spot_intro q5 q13 2 (HPrime.num p) 17 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 6 q12 17 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q5 q13 5 (b / a) 17 rfl rfl) (Tropic.Op.subRow q5 (b / a) (HPrime.num p))
     have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
     have q19 := @Iff.mp (1 ≤ b / a) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (b / a))) (Tropic.Op.leSub q5 q6 (b / a)) hb
     have q20 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 q19)
     have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     have q22 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ q21
     have q23 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q22)
     have q24 := @div_le_iff₀' _ _ _ q23 (HPrime.num p) b _ (And.left r)
     have q25 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 (b / a) (HPrime.num p)) (Iff.mpr q24 (And.right (And.right r)))
     have q26 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q13 6 q12 17 rfl rfl) q25
     have q29 := fun (q9 : ¬Tropic.Promo q5 true q6 (HPrime.num p)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q9) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 6))) q26 :); (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro q5 _ 0 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                                   (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
     let q31 := Tropic.Step.two q5
     have q32 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) num (Tropic.Step.cmp_link _ q31 _ _ q30 q8) (Tropic.Mag.rootMark q5 (Scale.v g))
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.radd q5 q13 q2 _ (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5
       (b / a) 17 rfl rfl) (@Tropic.Op.subRow q5 _ q6)) _ (@Tropic.Lin.rzNeg q5 q13 _ q17)) _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 17 rfl rfl) q6 _
       (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 3 q11 17 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 q13 7 _ 17 rfl rfl)
       (@Tropic.Op.subRow q5 _ _)))
     have q45 := fun (q43 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q43)
     have q46 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) (Classical.byContradiction q45)
     have q47 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)) (Tropic.Pack.spot (Nat.pow 17 0)) q46
     have q66 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 3 q11 17 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 q13 7 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q67 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) (Classical.byContradiction q45)
     have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q67 2
     have q79 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
     have q81 := fun (q1 : ¬Scale.Mod g q2) => have q37 := (fun (q35 : Tropic.Cmp q5 q31 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q13 _ _ q6 _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) q2 _
       (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q13 _ q31 q2 _ (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) q35 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
       (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q13 _ 17 rfl rfl)) :); have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ false q2 _ q34) (Tropic.Pack.spot (Nat.pow 17 0)) q38 :); have q58 := (fun (q40 : Tropic.Cmp q5 q31 q2 q12) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 6 q12 17 rfl rfl) q40 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q51 := (fun (q49 : Tropic.Good q5 true false q12) => Tropic.Step.cmp_link _ _ _ _ q40
       (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Step.sign_zero _ _ q49 q25) :); have q53 := (fun (q42 : ¬Tropic.Cmp q5 q31 q12 (HPrime.num p)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 4))) (@Tropic.Lin.ofGood q5 q13 _ q12 _ _ _ q14 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q42) :); (Tropic.Lin.finish q5 q13 true q12 false (Tropic.Pack.spot
       (Nat.pow 17 6)) (Tropic.spot_intro q5 q13 6 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.spot
       (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q48) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) q51 :) :);
       have q54 := (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 6 q12 17 rfl rfl) _ _ q16 (Classical.byContradiction q53) q54
       (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q56 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q41 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) q1 q8 _ q56 (@Tropic.checked q5 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q13 6 q12 17 rfl rfl) q58 :); have q63 := (fun (q33 : ¬Tropic.Cmp q5 q31 q2 q11) => have q60 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 3 q11 17 rfl rfl) q33 :);
       have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 6)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q60 :); (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 17 1))
       (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q61) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 17 rfl rfl) (Classical.byContradiction q63) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q73 := (fun
       (q70 : Tropic.Good q5 true false q11) => have q71 := (Tropic.Step.sign_zero _ _ q70 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@HPrime.num_two_le p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63)
       (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) q71 :) :); have q75 := (fun (q65 : ¬Tropic.Cmp q5 q31 q11 (HPrime.num p)) => have q69 := (Tropic.Lin.plus _ _ _ _ _ q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q65) :); (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q5 q13 3 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
       (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
       (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) q73 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :);
       have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q11 17 rfl rfl) _ _ q16 (Classical.byContradiction q75) q76 (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q78 := (Tropic.Mag.plus _ _ _ _ q32 _
       (Tropic.Mag.plus _ _ _ _ q64 _ q77) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 17 rfl rfl) q1 q8 _ q78 q79 :); (Tropic.Mag.finish _ _ q80 :)
     exact Classical.byContradiction q81)
  suffices (F (a*1) (a*(b/a))).val ≤ₐ[g.v] 0 by
    rw [mul_one,mul_div_cancel₀ _ r.1.ne'] at this
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := slope * share p a b
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Scale.R.val (F a b) - (Scale.R.val (f a b) - q2)
     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (@Iff.refl _) (e r)
     let q9 := Scale.R.val (f a b) - q2
     let q10 := max q9 0
     let q11 := Tropic.Step.zero q4
     let q12 := Tropic.Op.sub q4 q10 q11
     let q13 := Tropic.Op.sub q4 q10 q9
     let q14 := Scale.R.val (F a b) - 0
     let q15 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => q12) fun h => q13))) (Tropic.fork q4 7
       (Tropic.fork q4 5 (fun h => q9) (Tropic.fork q4 6 (fun h => q11) fun h => q14)) (Tropic.fork q4 8 (fun h => Scale.R.val (F a b)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max q14 0) q14) fun h => max q14 0))) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 4 q13 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q10 21 rfl rfl) (Tropic.Op.subRow q4 q10 q9)
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q11 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q10 21 rfl rfl) (Tropic.Op.subRow q4 q10 q11)
     have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
     have q19 := Tropic.spot_intro q4 q15 8 (Scale.R.val (F a b)) 21 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q14 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q11 21 rfl rfl) _ _ q19 (Tropic.Op.subRow q4 (Scale.R.val (F a b)) q11)
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q4 q15 7 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 21 rfl rfl)
       (@Tropic.Op.subRow q4 _ q14))) _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q6 _ (@Tropic.spot_intro q4 q15 0 q6 21 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 5 q9 21 rfl rfl) _ _ q19 (@Tropic.Op.subRow q4 _ q9)))
     have q22 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
     let q25 := Tropic.Step.two q4
     have q29 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q4 q15 6 q11 21 rfl rfl) rfl
     have q33 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1))) 21 rfl rfl
     have q48 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q4 q15 9 _ 21 rfl rfl) (Tropic.Op.maxX q4 q14 q11)
     have q60 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
     have q62 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (f a b)) q2) => have q27 := (fun (q26 : ¬Tropic.Cmp q4 (Scale.v g) q5 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q35 := (fun (q24 : ¬Tropic.Cmp q4 q25 q10 q12) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 3 q12 21 rfl rfl) q24 :);
       have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q29 (Tropic.Pack.spot (Nat.pow 21 3)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q10 _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q31 :);
       (Tropic.Lin.finish q4 q15 false q10 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q15 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
       (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 3)))) q32 0 q33 q28 :) :); have q37 := (fun
       (q23 : ¬Tropic.Good q4 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 (Tropic.Op.maxComp q4 q9 q11 q23) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :);
       have q39 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q15 4 q13 21 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 4))) q39 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q10 21 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q7)
       (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q45 := (fun (q41 : Tropic.Promo q4 true q12 (max q14 0)) => have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q25 q10 _
       (Tropic.spot_intro q4 q15 2 q10 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 3 q12 21 rfl rfl) (Classical.byContradiction q35) q28 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q15 _ q25 q12 _
       (Tropic.spot_intro q4 q15 3 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 21 rfl rfl) (@Tropic.Step.promo_cmp q4 q12 _ _ q41) (@Tropic.Step.cmp_link q4 q25 q10 q12 (Classical.byContradiction q35) q28)
       (@Tropic.Mag.twoMark q4 _))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q15 10 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this)
       (@Tropic.Step.cmp_link q4 q25 q12 _ (@Tropic.Step.promo_cmp q4 q12 _ _ q41) (@Tropic.Step.cmp_link q4 q25 q10 q12 (Classical.byContradiction q35) q28)) _ q43 (@Tropic.checked q4 q15 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :);
       have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q15 10 _ 21 rfl rfl) q45 :); have q54 := (fun (q51 : Tropic.Good q4 true true q12) => have q52 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q4 q9 q11) q51 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 q52 :) :); have q56 := (fun (q8 : ¬Tropic.Promo q4 false q12 q6) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 21 rfl rfl) q8 :);
       have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q48 (Tropic.Pack.spot (Nat.pow 21 0)) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q46 _ q49 :);
       (Tropic.Lin.finish q4 q15 true q12 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q4 _ 3 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
       (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q50) 0
       (@Tropic.checked q4 q15 _ 21 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 :);
       have q59 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q25 q10 _ (Tropic.spot_intro q4 q15 2 q10 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 3 q12 21 rfl rfl)
       (Classical.byContradiction q35) q28 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q15 _ q25 q12 _ (Tropic.spot_intro q4 q15 3 q12 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 0 q6 21 rfl rfl) q57 q58
       (@Tropic.Mag.twoMark q4 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 21 rfl rfl) q7 (Tropic.Step.cmp_link _ q25 _ _ q57 q58) _ q59 q60 :);
       (Tropic.Mag.finish _ _ q61 :)
     exact Classical.byContradiction q62)
  refine telescope_chunk (f := fun x y => F (a*x) (a*y)) gg hb mb zero_lt_one (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                   let q5 := Tropic.Step.one q4
                                                                                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                   have q9 := Tropic.Op.scaleInv _ q5 _ _ (Tropic.Op.oneRow q4)
                                                                                   have q10 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => 1⁻¹ }) 1 ((1)⁻¹) 5 rfl rfl
                                                                                   have q11 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => 1⁻¹ }) 0 q5 5 rfl rfl
                                                                                   have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q9)
                                                                                   have q13 := Tropic.Lin.ofZero q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => 1⁻¹ }) true ((1)⁻¹) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 0)) 1)))) q12
                                                                                   have q16 := fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) 1⁻¹ q5) => have q14 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 5 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) :);
                                                                                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 5 rfl rfl) _ q14 0 (@Tropic.checked q4 _ _ 5 rfl rfl) (Tropic.Op.scalePos q4
                                                                                     ((1)⁻¹) 0 0 q9) :)
                                                                                   have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => 1⁻¹ }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                     (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 5 1))))) 5 rfl rfl
                                                                                   have q20 := fun (q1 : ¬Scale.Mod g 1⁻¹) => have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (Classical.byContradiction q16) (Tropic.Step.cmp_z q4
                                                                                     (Scale.v g) ((1)⁻¹) q5 q1) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q10 q1 q7 _ q17 q18 :);
                                                                                     (Tropic.Mag.finish _ _ q19 :)
                                                                                   exact Classical.byContradiction q20)) ?_ ?_ ?_
  · intro x y hx xy hy
    obtain ⟨l,w,h⟩ := rr hx xy hy
    rw [mul_one]
    have r' := r.left (l.trans w) h
    have r₁ := r'.left l w
    have r₂ := r'.right l w
    have add := congrArg (slope * ·) (r'.add r₁.pos)
    rw [mul_add] at add
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := a * y
     let q3 := Scale.R.val (F a q2)
     let q4 := a * x
     let q5 := Scale.R.val (F a q4) + Scale.R.val (F q4 q2)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     let q9 := f q4 q2
     let q10 := Scale.R.val (F q4 q2) - (Scale.R.val q9 - slope * share p q4 q2)
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q8 q10) (@Iff.refl _) (e r₂)
     let q13 := q3 - q5
     let q14 := max q13 0
     let q15 := Tropic.Step.zero q7
     let q16 := Tropic.Op.sub q7 q14 q15
     let q17 := q3 - (Scale.R.val (f a q2) - slope * share p a q2)
     let q18 := Scale.R.val (F a q4) - (Scale.R.val (f a q4) - slope * share p a q4)
     let q19 : (Tropic.Basis q7) := { base := 51, env := Tropic.fork q7 12 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q8) fun h => q14)) (Tropic.fork q7 3 (fun h => q16)
                                        (Tropic.fork q7 4 (fun h => Scale.R.val (F a q4)) fun h => Scale.R.val (F q4 q2)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q5) (Tropic.fork q7 7 (fun h => q13) fun h => q3)) (Tropic.fork q7 10
                                        (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q14 q13) fun h => q15) (Tropic.fork q7 11 (fun h => Scale.R.val (f a q2) - slope * share p a q2) fun h => slope * share p a q2)))) (Tropic.fork q7 18
       (Tropic.fork q7 15 (Tropic.fork q7 13 (fun h => Scale.R.val (f a q2)) (Tropic.fork q7 14 (fun h => q17) fun h => Scale.R.val (f a q4) - slope * share p a q4)) (Tropic.fork q7 16 (fun h => slope * share p a q4) (Tropic.fork q7 17
       (fun h => Scale.R.val (f a q4)) fun h => q18))) (Tropic.fork q7 21 (Tropic.fork q7 19 (fun h => Scale.R.val q9 - slope * share p q4 q2) (Tropic.fork q7 20 (fun h => slope * share p q4 q2) fun h => Scale.R.val q9)) (Tropic.fork q7 23
       (Tropic.fork q7 22 (fun h => Scale.R.val (f a q4) + Scale.R.val q9) fun h => Tropic.Op.sub q7 (Scale.R.val (f a q2)) (Scale.R.val (f a q4) + Scale.R.val q9)) (Tropic.fork q7 24 (fun h => slope * share p a q4 + slope * share p q4 q2)
       fun h => Tropic.Op.sub q7 (slope * share p a q4 + slope * share p q4 q2) (slope * share p a q2))))) }
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 7 q13 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q5 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q3 51 rfl rfl) (Tropic.Op.subRow q7 q3 q5)
     have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q19 9 _ 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 q13 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) (Tropic.Op.subRow q7 q14 q13)
     have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 51 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 6 q5 51 rfl rfl) rfl)) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _ (@Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) q15 _ (@Tropic.spot_intro q7 q19 10 q15 51 rfl rfl) q14 _
       (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) (@Tropic.Op.subRow q7 q14 q15))) _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 11 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 12 _ 51 rfl rfl) _ _
       (@Tropic.spot_intro q7 q19 13 _ 51 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q17 _ (@Tropic.spot_intro q7 q19 14 q17 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 11 _ 51 rfl rfl) q3 _
       (Tropic.spot_intro q7 q19 8 q3 51 rfl rfl) (@Tropic.Op.subRow q7 q3 _)) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 16 _ 51 rfl rfl) _ _
       (@Tropic.spot_intro q7 q19 17 _ 51 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 19 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 20 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 21 _ 51 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
       (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q10 _ (@Tropic.spot_intro q7 q19 0 q10 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 19 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 5 _ 51 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 18 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 4 _ 51 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 16 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 20 _ 51 rfl rfl) _ _
       (@Tropic.spot_intro q7 q19 24 _ 51 rfl rfl) rfl)) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 25 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 12 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 24 _ 51 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 17 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 21 _ 51 rfl rfl) _ _
       (@Tropic.spot_intro q7 q19 22 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 23 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 22 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 13 _ 51 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
     have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q15)
     have q32 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q19 10 q15 51 rfl rfl) q31
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q30) (Tropic.Pack.spot (Nat.pow 51 10)) q32
     let q36 := Tropic.Step.two q7
     have q37 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _ (@Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 10 q15 51 rfl rfl) q14 _
       (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) (@Tropic.Op.subRow q7 q14 q15)))
     have q38 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q7 q19 10 q15 51 rfl rfl) rfl
     have q51 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q8 q17) (@Iff.refl _) (e r')
     have q61 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q8 q18) (@Iff.refl _) (e r₁)
     have q69 := @Iff.mp (Scale.R.val (f a q2) ≤ Scale.R.val (f a q4 + q9)) (Tropic.Good q7 true true (Tropic.Op.sub q7 (Scale.R.val (f a q2)) (Scale.R.val (f a q4) + Scale.R.val q9))) (@Tropic.Op.leSub q7 _ _) (Iff.mp (@RTrop.le G _ _)
       (subadd _ _ _ r' l w))
     have q70 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q19 23 _ 51 rfl rfl) q69
     have q71 := Tropic.spot_intro q7 q19 25 (Tropic.Op.sub q7 (slope * share p a q4 + slope * share p q4 q2) (slope * share p a q2)) 51 rfl rfl
     have q72 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) add)
     have q73 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q71 q72)
     have q83 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))))) 51 rfl rfl
     have q85 := fun (q1 : ¬AlmostLE (Scale.v g) q3 q5) => have q42 := (fun (q41 : ¬Tropic.Cmp q7 (Scale.v g) q8 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42)
       (Tropic.Step.cmp_z _ _ _ _ q11) :); have q45 := (fun (q35 : ¬Tropic.Cmp q7 q36 q14 q16) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 51 10)) q38 (Tropic.Pack.spot (Nat.pow 51 3)) q39 :); (Tropic.Lin.finish q7 q19 false q14 false (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10))
       (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q7 q19 _ 51 rfl rfl) q43 :) :); have q47 := (fun (q34 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q14 q13)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 (Tropic.Op.maxComp q7 q13 q15 q34) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
       (@Tropic.spot_intro q7 q19 9 _ 51 rfl rfl) q48 :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 51 rfl rfl) _ _
       (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rootMark q7 (Scale.v g)) :); have q57 := (fun (q50 : Tropic.Promo q7 true q16 q17) =>
       have q53 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q50) q52 :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q36 q14 _
       (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) (Classical.byContradiction q45) q43 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ q36 q16 _
       (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 14 q17 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q50) q52 (@Tropic.Mag.twoMark q7 _))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q19 14 q17 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 51 rfl rfl) q51 q53 _ q55 (@Tropic.checked q7 q19 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q7 q19 14 q17 51 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q58 :); have q65 := (fun
       (q60 : Tropic.Promo q7 false q16 q18) => have q62 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60) q52 :); have q63 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q7 q19 _ _
       (@Tropic.Mag.weak q7 q19 _ q36 q14 _ (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) (Classical.byContradiction q45) q43 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ q36 q16 _
       (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) q18 _ (Tropic.spot_intro q7 q19 18 q18 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) q52 (@Tropic.Mag.twoMark q7 _))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q19 18 q18 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 51 rfl rfl) q61 q62 _ q63 (@Tropic.checked q7 q19 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q7 q19 18 q18 51 rfl rfl) q65 :); have q78 := (fun (q75 : Tropic.Good q7 true true q16) => have q76 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q7 q13 q15) q75 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q45) q43 q76 :) :); have q80 := (fun (q12 : ¬Tropic.Promo q7 false q16 q10) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q10 51 rfl rfl) q12 :);
       have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 18)) q66 (Tropic.Pack.spot (Nat.pow 51 0)) q67 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q59) _
       (Tropic.Lin.plus _ _ _ _ _ q68 _ q73) :); (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 51 3)) (@Tropic.spot_intro q7 _ 3 q16 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 51 9)) (Tropic.Pack.spot (Nat.pow 51 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3))
       (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 19)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))))))) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25)))))) q74 0 (@Tropic.checked q7 q19 _ 51 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :);
       have q82 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q36 q14 _ (Tropic.spot_intro q7 q19 2 q14 51 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl)
       (Classical.byContradiction q45) q43 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ q36 q16 _ (Tropic.spot_intro q7 q19 3 q16 51 rfl rfl) q10 _ (Tropic.spot_intro q7 q19 0 q10 51 rfl rfl) q81 q52
       (@Tropic.Mag.twoMark q7 _))) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q10 51 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 51 rfl rfl) q11 (Tropic.Step.cmp_link _ q36 _ _ q81 q52) _ q82 q83 :);
       (Tropic.Mag.finish _ _ q84 :)
     exact Classical.byContradiction q85)
  · intro x y hx xy hy step
    obtain ⟨l,w,h⟩ := rr hx xy hy
    have r' := (r.left (l.trans w) h).right l w
    have h₂ : a*y ≤ 2*(a*x) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hx,step]) r.1.le
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (F (a * x) (a * y))
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := q2 - (Scale.R.val (f (a * x) (a * y)) - slope * share p (a * x) (a * y))
     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (@Iff.refl _) (e r')
     let q9 := q2 - 0
     let q10 := max q9 0
     let q11 := Tropic.Op.sub q4 q10 (Tropic.Step.zero q4)
     let q12 := max (Scale.R.val (f (a * x) (a * y)) - slope * share p (a * x) (a * y)) 0
     let q13 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => q11) fun h => q9))) (Tropic.fork q4 7
       (Tropic.fork q4 5 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => q2) fun h => Tropic.Op.sub q4 q10 q9)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q12 (Scale.R.val (f (a * x) (a * y)) - slope * share p (a * x) (a * y)))
       (Tropic.fork q4 9 (fun h => Scale.R.val (f (a * x) (a * y)) - slope * share p (a * x) (a * y)) fun h => q12))) }
     have q14 := Tropic.spot_intro q4 q13 5 (Tropic.Step.zero q4) 23 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 4 q9 23 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q4 q13 6 q2 23 rfl rfl) (Tropic.Op.subRow q4 q2 (Tropic.Step.zero q4))
     have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q13 7 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl) (Tropic.Op.subRow q4 q10 q9)
     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 9 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q13 10 q12 23 rfl rfl)
       (@Tropic.Op.subRow q4 q12 _))) _ (@Tropic.Lin.radd q4 q13 q6 _ (@Tropic.spot_intro q4 q13 0 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 9 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q4 q13 6 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 _))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q11 _ (@Tropic.spot_intro q4 q13 3 q11 23 rfl rfl) _ _ q14 q10 _ (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 _))) _ q18
     have q20 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
     have q21 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
     have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q14 (Tropic.Step.of_zero _ _ false q21)
     have q23 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q22 2
     let q26 := Tropic.Step.two q4
     have q27 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q11 _ (@Tropic.spot_intro q4 q13 3 q11 23 rfl rfl) _ _ q14 q10 _ (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl)
       (@Tropic.Op.subRow q4 q10 _)))
     have q28 := Tropic.Lin.ofGood _ _ false q10 false _ _ q14 rfl
     have q43 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 q12) (@Iff.refl _) (short _ _ r' h₂)
     have q52 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q4 q13 8 _ 23 rfl rfl) (@Tropic.Op.maxX q4 _ _)
     have q64 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
     have q66 := fun (q1 : ¬AlmostLE (Scale.v g) q2 0) => have q32 := (fun (q31 : ¬Tropic.Cmp q4 (Scale.v g) q5 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32)
       (Tropic.Step.cmp_z _ _ _ _ q7) :); have q35 := (fun (q25 : ¬Tropic.Cmp q4 q26 q10 q11) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 3 q11 23 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 23 5)) q28 (Tropic.Pack.spot (Nat.pow 23 3)) q29 :); (Tropic.Lin.finish q4 q13 false q10 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
       (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q4 q13 _ 23 rfl rfl) q33 :) :); have q38 := (fun (q24 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q10 q9)) =>
       have q36 := (Tropic.Op.maxComp q4 q9 (Tropic.Step.zero q4) q24 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :);
       have q40 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q13 7 _ 23 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q40 :);
       have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl)
       (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q49 := (fun (q42 : Tropic.Promo q4 true q11 q12) => have q45 := (Tropic.Step.cmp_link _ q26 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q42) q44 :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q26 q10 _ (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl) q11 _
       (Tropic.spot_intro q4 q13 3 q11 23 rfl rfl) (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q26 q11 _ (Tropic.spot_intro q4 q13 3 q11 23 rfl rfl) q12 _
       (Tropic.spot_intro q4 q13 10 q12 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) q44 (@Tropic.Mag.twoMark q4 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 10 q12 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q13 1 q5 23 rfl rfl) q43 q45 _ q47 (@Tropic.checked q4 q13 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 10 q12 23 rfl rfl) q49 :);
       have q59 := (fun (q56 : Tropic.Good q4 true true q11) => have q57 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q4 q9 (Tropic.Step.zero q4)) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 q57 :) :);
       have q61 := (fun (q8 : ¬Tropic.Promo q4 true q11 q6) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 23 rfl rfl) q8 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q52
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q50 _ q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q20 _ q41) _ q54 :); (Tropic.Lin.finish q4 q13 true q11 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q4 _ 3 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
       (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) q55 0 (@Tropic.checked q4 q13 _ 23 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :);
       have q63 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q26 q10 _ (Tropic.spot_intro q4 q13 2 q10 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 3 q11 23 rfl rfl)
       (Classical.byContradiction q35) q33 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q26 q11 _ (Tropic.spot_intro q4 q13 3 q11 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q13 0 q6 23 rfl rfl) q62 q44
       (@Tropic.Mag.twoMark q4 _))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 23 rfl rfl) q7 (Tropic.Step.cmp_link _ q26 _ _ q62 q44) _ q63 q64 :);
       (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)
  · change Legal (fun y => f _ _ - G.res' _ (ms (a*1) (a*y)))
    exact fun I =>
            plot_fun fun J r x a_1 =>
              Plot.app
                (Plot.app (Scale.legal_sub J)
                  (Plot.app (Plot.app (lf J) (legal_auto (a * 1) J))
                    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                      (fun ρ => ρ.1.2 * ρ.2)
                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                        (legal_auto
                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J)
                        ‹Plot x›))))
                (Plot.app
                  (Plot.app (Scale.legal_res' J)
                    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                      (fun ρ => ρ.1.2 * ρ.2)
                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                        (legal_auto
                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty slope) J)
                        (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                          (fun ρ => min ρ.1.2 ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                            (legal_auto
                              (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 1) J)
                            (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                              (fun ρ => max ρ.1.2 ρ.2)
                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                (legal_auto
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0)
                                  J)
                                (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                                  (fun ρ => ρ.1.2 / ρ.2)
                                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                      (legal_auto Transfer.Prog.empty J)
                                      (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                        (fun ρ => Real.log ρ.2)
                                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                          (legal_auto Transfer.Prog.empty J)
                                          (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                                            (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2)
                                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                                (legal_auto Transfer.Prog.empty J)
                                                (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                                                  (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                    (legal_auto
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ)
                                                        Transfer.Prog.empty a)
                                                      J)
                                                    ‹Plot x›)))
                                              (legal_auto (a * 1) J))))))
                                    (legal_auto (HPrime.log p) J))))))))))
                  (plot_proof fun i => ms (a * 1) (a * x i)))

end OAI.NumberTheory.RankCircuits.VF
