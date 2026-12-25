-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits

/-!
# Dyadic thickening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Play
open ScaleSeq

private theorem ceiling_pow (s : Stamp) (j : ℤ) (h : s.t = 2 ^ j) (n : ℕ)
    (hj : 0 ≤ n + j) :
    ∃ m : ℕ, ⌈((2^n : ℕ) : ℝ) * s.t⌉₊ = 2^m := by
  refine ⟨(n+j).toNat, ?_⟩
  suffices ((2^n : ℕ) : ℝ) * s.t = ((2^(n+j).toNat : ℕ) : ℝ) by rw [this,Nat.ceil_natCast]
  rw [h]
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
    ← zpow_natCast, Int.toNat_of_nonneg hj]

theorem dyad_of_t (u : Play) (s : Stamp) (j : ℤ) (h : s.t = 2 ^ j) :
    u.z.Dyad (lip s) := by
  unfold Params.Dyad
  rw [show u.z.n = 2^Qbits 1000000000 from u.invites.precision]
  have hj : std (- (j : ℝ)) ≤ (Qbits 1000000000 : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             let q4 := Tropic.Step.two q3
                                                             let q5 := hlog (Q 1000000000)
                                                             let q6 := Tropic.Step.one q3
                                                             have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                                             have q10 := fun (q8 : Tropic.Good q3 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                             have q12 := Tropic.Op.subRow q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))
                                                             have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j)))
                                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast
                                                               (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) }) 3 (Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) 11 rfl rfl
                                                             have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j)))
                                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast
                                                               (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) }) 4 (hnatCast (Qbits 1000000000)) 11 rfl rfl
                                                             have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j)))
                                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast
                                                               (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) }) 2 (std (-Int.cast j)) 11 rfl rfl
                                                             have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
                                                             have q17 := Tropic.Op.subRow q3 q5 (hnatCast (Qbits 1000000000))
                                                             have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q3 _ 1 q5 11 rfl rfl) q17
                                                             have q19 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                                                             have q25 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j)))
                                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast
                                                               (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) }) 5 (Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000))) 11 rfl rfl
                                                             have q26 := Tropic.Op.leSub q3 q5 (hnatCast (Qbits 1000000000))
                                                             have q27 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) q26 (@And.left _ _ (@Qbits_cmp _))
                                                             have q34 := fun (q32 : Tropic.Good q3 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q5) (@And.left _ _
                                                               (@logQ_large _)) (Tropic.Step.of_zero q3 q5 true q32)
                                                             have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j)))
                                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast
                                                               (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) }) 0 q6 11 rfl rfl
                                                             have q38 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j)))
                                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast
                                                               (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast (Qbits 1000000000)))) }) 1 q5 11 rfl rfl
                                                             have q39 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j))) (Tropic.fork q3 3
                                                               (fun h => Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast
                                                               (Qbits 1000000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                             have q41 := fun (q1 : ¬LE.le (α := Hy ℝ) (std (-Int.cast j)) (hnatCast (Qbits (OfNat.ofNat (nat_lit 1000000000))))) => have q23 := (fun (q21 : ¬Tropic.Good q3 true false
                                                               (Tropic.Op.sub q3 (std (-Int.cast j)) (hnatCast (Qbits 1000000000)))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q21)) :);
                                                               have q24 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 (Classical.byContradiction q23) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q24
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q25 q27) :); have q30 := (fun (q11 : ¬Tropic.Promo q3 true q5 (std (-Int.cast j))) =>
                                                               have q20 := (Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q3 _ q5 _ _ _ q15 q11) :); (Tropic.Lin.finish q3
                                                               ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => std (-Int.cast j))) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                               (std (-Int.cast j)) (hnatCast (Qbits 1000000000))) (Tropic.fork q3 4 (fun h => hnatCast (Qbits 1000000000)) fun h => Tropic.Op.sub q3 q5 (hnatCast
                                                               (Qbits 1000000000)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q20 _ q28) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q5) (@And.left _ _ (@logQ_large _))) :) :);
                                                               have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q36 := (Tropic.Mag.weak _ _ _ q4 _ _ q15 _ _ q35 (And.left (trop_std (-Int.cast j)))
                                                               (Tropic.Step.cmp_link _ q4 _ _ q31 q34) (Tropic.Mag.rootMark q3 q4) :); have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q3 _ q4 q4 q5 _
                                                               (@Tropic.spot_intro q3 _ 1 q5 11 rfl rfl) _ _ q15 q31 q34 (Tropic.Mag.rootMark q3 q4)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q38 q7 q10 _ q37 q39 :);
                                                               (Tropic.Mag.finish _ _ q40 :)
                                                             exact Classical.byContradiction q41)
  (suffices q0 : ∀ (capture : ℕ), LE.le (α := ℝ) (-Int.cast j) (Nat.cast capture) → ∃ (k : ℕ), Stamp.m s (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Qbits 1000000000
      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q17 : (NSA.Obj.El (fixed ℕ)) := 2 ^ q4
      have q31 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (-Int.cast j)) _ (fun i => -Int.cast j) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (-Int.cast j)) :);
        have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (-Int.cast j) (Nat.cast (q2 (q10.run i)))) => have q24 := (fun (q12 : NSA.Obj.El (fixed ℕ)) (q13 : Reidx q10.stage)
        (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13.stage q12 q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.tr_std q13.stage Stamp s) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx q1 _ _ q4 q2 q3 q10) q13)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ ((fun i => Nat.cast 2 ^ q2
        (q10.run (q13.run i)) : (ShelfModel.Sample → ℕ)) :) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (lip s) q17) _ q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q12) _ (@Transfer.Prog.models_push _ _ _ _ _ q12 _ q14 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ ℕ _)) q15) :);
        (Transfer.tr_eq _ _ (Slot.m (lip s) q17) _ _ _ q21 q22 :) :); have q25 := (@Transfer.tr_ex q10.stage (fixed ℕ) (fun i => ℕ) ((fun k => Slot.m (lip s) q17 = 2 ^ k : (NSA.Obj.El (fixed ℕ) → Prop)) :) (fun i k => Stamp.m s
        (Nat.cast 2 ^ q2 (q10.run i)) = Nat.cast 2 ^ k :) (@Transfer.tr_std q10.stage Type ℕ) q24 :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 _ (q11 q26)) :); (Transfer.doneBase q10.stage _ q27 :) :);
        (Transfer.dischargeProof _ _ _ hj _ q9 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
      exact Transfer.doneClose _ _ q31); clear hj; intro capture hj)
  exact ceiling_pow s j h _ (neg_le_iff_add_nonneg.mp (by exact_mod_cast hj))

theorem thicken (u : Play) (s : Stamp) :
    ∃ t : Stamp, s ≤ t ∧ u.z.Dyad (lip t) ∧ ceiling u.κ t ≤ 4 * ceiling u.κ s := by
  obtain ⟨j,h,k⟩ := exists_mem_Ico_zpow s.t_pos (show (1:ℝ) < 2 by norm_num)
  let t := { s with t := 2^(j+1), t_pos := by positivity }
  have ht : t.t ≤ 2 * s.t := by
    change (2:ℝ)^(j+1) ≤ _
    rw [zpow_add₀ (by norm_num), zpow_one]; linarith
  refine ⟨t,⟨Band.subset_iff.mpr ⟨le_rfl,le_rfl⟩,k.le⟩, u.dyad_of_t t (j+1) rfl, ?_⟩
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.t_pos.le ht 2) u.factor_pos.le)
    s.pos.le).trans ?_
  unfold ceiling
  exact (le_of_eq (by ring))

end OAI.NumberTheory.ShaFiniteness.Init.Play
