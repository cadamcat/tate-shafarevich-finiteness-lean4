-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Square
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Broadcast

/-!
# Sections of multiplexed cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Cutting

variable (u : Cutting) (C D : u.Channel)

def fieldCut : u.sq.Sections :=
  fun w => (u.band w).link.cold.cut (C.mix _)

def sideCut (s : u.sq.menu) : (u.sq.slot s).obj.Cut :=
  (u.tile s).cold.cut (C.mix _)

private theorem level_st : HasSt C.level (sts C.level) :=
  has_sts (by (set_option backward.isDefEq.respectTransparency false in
               let q2 := (Play.z u.toPlay).G
               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q4 := @Scale.instIsStrictOrderedRingR q2
               let q5 : Tropic.Kit := { K := Scale.R q2, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
               have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Play.Channel.level C) (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => Play.Channel.level C) }) 1
                 (Tropic.Step.one q5) 7 rfl rfl
               have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Play.Channel.level C) (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => Play.Channel.level C) }) 0
                 (Tropic.Op.sub q5 (Play.Channel.level C) (Tropic.Step.one q5)) 7 rfl rfl
               have q8 := @Iff.mp (Play.Channel.level C ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Play.Channel.level C) (Tropic.Step.one q5))) (@Tropic.Op.leSub q5 _ _) (@Play.Channel.level_le u.toPlay C)
               have q9 := Tropic.Lin.ofGood _ _ _ (Play.Channel.level C) _ _ _ q7 q8
               have q11 := Tropic.Lin.ofZero _ _ true (Play.Channel.level C) _ (@Tropic.Lin.radd q5 _ _ _ q7 _ _ q6 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ _))
               have q17 := fun (q1 : ¬Grow 2 (Play.Channel.level C) 1) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q6 q1) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 7 0))) q9 :); have q15 := (fun (q12 : Tropic.Good q5 true true (Play.Channel.level C)) => have q13 := (Tropic.Step.sign_zero q5 (Play.Channel.level C)
                 (@Play.Channel.level_nonneg u.toPlay C) q12 :); (Tropic.Step.cmp_z q5 (Tropic.Step.two q5) (Play.Channel.level C) (Tropic.Step.one q5) q1 q13 :) :);
                 (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Play.Channel.level C) (Tropic.Step.one q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => Play.Channel.level C) }) true
                    (Play.Channel.level C) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0
                    (@Tropic.checked q5 _ _ 7 rfl rfl) q15 :)
               exact Classical.byContradiction q17))

theorem len_fieldCut (w) :
    len (u.fieldCut C w) = max w 0 * sts C.level := by
  have h := (u.band w).link.cold.st_len (C.mix _)
  rw [C.dim_mix (u.band w).width, show u.z.G.res (screen w) = _ from u.z.G.res_std (max w 0)] at h
  exact h.unique ((HasSt.ofReal _ _).mul (u.level_st C))

theorem len_sideCut (s) :
    len (u.sideCut C s) = s.val.width * sts C.level := by
  have h := (u.tile s).cold.st_len (C.mix _)
  rw [C.dim_mix (u.lip_live s).mu,
    show u.z.G.res (lip s).mu = u.z.G.ofReal s.val.width by rw [Play.lip_mu,Scale.res_std]] at h
  exact h.unique ((HasSt.ofReal _ _).mul (u.level_st C))

theorem len_field_inf :
    len (u.fieldCut C 1 ⊓ u.fieldCut D 1) =
      sts (ravg fun i => (C.crop 1 i ⊓ D.crop 1 i).dim) := by
  have h := (u.band 1).link.cold.st_len (C.mix _ ⊓ D.mix _)
  rw [RC.Cold.Link.cut_inf,C.dim_mix_inf D (u.band 1).width] at h
  rw [← show screen 1 = 1 by unfold screen; (suffices q0 : @Eq ℝ (max 1 0) 1 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max 1 0)
                                                have q2 := Transfer.tr_eq _ _ _ _ _ _ q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                exact Transfer.finish _ _ q2 (fun (q3 : ShelfModel.Sample) => q0))); simp]
  exact h.sts_eq.symm

theorem eval_fieldCut (s w) :
    (u.sq.ev s w).map (u.fieldCut C w) ≤ u.sideCut C s := by
  have h := (u.tile s).cold.cut_mono (C.eval_mix (u.lip_live s) (u.band w).width)
  rw [(u.band w).link.cold.cut_image] at h
  exact h

theorem vert_sideCut {A} (h : C.Wave D A) (s) :
    ((u.sq.slot s).vert A).map (u.sideCut C s) ≤ u.sideCut D s := by
  have k := (u.tile s).cold.cut_mono (h (u.lip_live s))
  rw [(u.tile s).cold.cut_image, ← u.playX_lift] at k
  exact k

theorem deg_fieldCut (w) : (u.sq.V w).deg (u.fieldCut C w) = 0 :=
  (u.band w).link.neutral (fun U => .of_le (u.z.sec_upper U))
    (.of_le (neg_nonpos.mp ((u.z.sec_lower _).trans_eq (C.ht_mix (u.band w).width))))

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
