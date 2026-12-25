-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Extracted for OAI.NumberTheory.EllipticRank from Recenter. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.VF.Spiral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth Square

set_option synthInstance.maxSize 4096

variable {p : HPrime} {x : ℝˢ}
variable {a b : ℝˢ}

lemma slot_exists (ha : 0 < a) (ab : a < b) (short : b ≤ 2*a) (tx : 0 < x) :
    ∃ s : Slot, s.a = a ∧ s.b = b ∧ s.t = x := by
  refine ⟨Slot.mk (HB.mk a b ha ab) x tx (by simpa), ?_⟩
  simp [Slot.a, Slot.b]

lemma SliceOK.share_mod (r : SliceOK p a b) (g : Scale) :
    g.Mod (share p a b) := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := share p a b
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := Tropic.Step.one q5
                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                               have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                               have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                               have q12 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (share_le r)
                               have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                               have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                               have q24 := fun (q1 : ¬Scale.Mod g q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1 (Tropic.Step.sign_zero q5 q2 (share_nonneg r) q15) :);
                                 have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                                 (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5
                                 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :);
                                 have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q10 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                 have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                               exact Classical.byContradiction q24)

lemma slot_slice (p : HPrime) (s : Slot) : SliceOK p s.a s.b :=
  ⟨s.a_pos,s.lt.le,s.b_le.trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left p.num_two_le s.a_pos.le)⟩

lemma slot_share (p : HPrime) (s : Slot) : s.t * p.log * share p s.a s.b = s.mu := by
  have e : hlog (s.b/s.a) = s.ell := by (suffices q0 : ∀ (s : Stamp), Real.log (s.b / s.a) = Band.ell s.toBand from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q4 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Slot.b s) (Slot.a s)
                                            have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
                                              (Slot.I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q7 :);
                                              have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _ (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (HB.a._proof_1 (Slot.I s)) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i => (q2 i).a) q9 q10 :); have q12 := (Transfer.Prog.models_push _
                                              (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s / Slot.a s) _ (fun i => (q2 i).b / (q2 i).a) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q11) :);
                                              have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Slot.b s / Slot.a s)) _ q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q7 :);
                                              have q15 := (Transfer.tr_eq _ _ (hlog (Slot.b s / Slot.a s)) (Slot.ell s) _ _ q13 q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
                                              (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q18 :)
                                            exact Transfer.doneClose _ _ q20); clear s; intro s); rfl
  rw [share,e,mul_assoc,mul_div_cancel₀ _ p.log_pos.ne']
  rfl

end OAI.NumberTheory.RankCircuits.VF
