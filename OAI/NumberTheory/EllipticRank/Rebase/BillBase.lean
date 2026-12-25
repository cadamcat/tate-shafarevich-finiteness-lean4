-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.CropGap
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable (z : Plates true) [Rooted z]

omit [Rooted z] in
theorem onDouble_sup {x p} (hp : z.Has p) {U V : (z.V x).Sub}
    (h : z.onDouble p (U ⊓ V) = z.onDouble p U ⊓ z.onDouble p V) :
    z.onDouble p (U ⊔ V) = z.onDouble p U ⊔ z.onDouble p V := by
  symm
  apply Sub.eq_of_le_of_dim_ge (sup_le (z.onDouble_mono p le_sup_left)
    (z.onDouble_mono p le_sup_right))
  have d := Sub.dim_inf_add_sup (z.onDouble p U) (z.onDouble p V)
  rw [← h,(z.free_onDouble hp _).dim,(z.free_onDouble hp _).dim,(z.free_onDouble hp _).dim,
    ← mul_add,← Sub.dim_inf_add_sup,mul_add] at d
  rw [(z.free_onDouble hp _).dim]
  exact (add_left_cancel d).ge

theorem vx_rebate {x y A p} (hp : z.Has p) (t : z.Pass x y A)
    {U : (z.V x).Sub} {D S : (z.V y).Sub}
    (h : (z.vx x y A).image U ⊔ D = S) :
    (z.onDouble p S).leak ((z.vy₂ p x y A).image (z.onDouble p U) ⊔ z.onDouble p D) ≤
      (1+z.Q.δ)*(z.height U.zone + z.height D.zone) := by
  subst S
  rw [Sub.leak_eq, sup_eq_left.mpr (sup_le (z.onDouble_vy t hp le_sup_left)
    (z.onDouble_mono p le_sup_right))]
  have g :
      2*z.B*((z.vx x y A).image U).leak D -
        ((z.vy₂ p x y A).image (z.onDouble p U)).leak (z.onDouble p D) ≤
      (1+z.Q.δ)*(z.height U.zone + z.height D.zone) := by
    obtain ⟨i,xi⟩ := z.vx_desc t
    obtain ⟨j,yj⟩ := z.vy₂_desc hp t
    rw [← Sub.leak_zone, xi, i.zone_image,Zone.leak_eq,sup_assoc,
      sup_eq_right.mpr D.lo, ← Zone.leak_eq,
      ← Sub.leak_zone,yj,j.zone_image,Zone.leak_eq _ (z.onDouble p D).zone,sup_assoc,
      sup_eq_right.mpr (z.onDouble p D).lo, ← Zone.leak_eq,
      z.zone_onDouble,z.zone_onDouble]
    exact z.Q.rebate_one hp _ _ _
  rw [Sub.leak_eq,mul_sub,Sub.leak_eq,(z.free_onDouble hp _).dim] at g
  rw [(z.free_onDouble hp _).dim]
  linarith only [g]

end Plates

theorem Params.full_powMat (z : Params) (p e) : z.Full (z.powMat p e) := by
  unfold powMat
  apply z.full_scalar
  (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (e : ℤ), ¬HPow.hPow (α := capture.K) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) e = OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instZeroElK._proof_1 z.k) _ q12 :); have q20 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q8 q5 :); have q18 := (fun
        (q6 : ShelfModel.Sample → ℤ) (q7 : Rep q1 e q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (powMat._proof_1 z p e) _ q10 :);
        have q14 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q11 q13) :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15) (q4 q15) (q6 q15) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q14 q16) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q22 :)
      exact Transfer.doneClose _ _ q24); clear p e; intro capture p e)
  exact zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
include u

theorem flat_restrict (x) : z.height (z.restrict U x).zone = 0 := by
  rw [z.zone_restrict]
  exact z.Q.ht_zero_inf u.ht (z.ht_v x)

set_option maxHeartbeats 4000000 in
theorem ev_red {s p y} (hs : z.Live s) (hp : z.Has p) (hy : z.Wide y) :
    z.onDouble p ((z.ev s y).preimage (z.restrict U s.mu)) =
      (z.ey₂ s p y).preimage (z.knot₂ U s p) := by
  rw [← u.ev_eq hs hy.width (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := q2.toSettings
                                 let q4 := Scale.v q3.sharp
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Tropic.Step.two q7
                                 let q9 := Params.floorWide q2
                                 let q10 := Tropic.Step.one q7
                                 let q11 := Tropic.Op.sub q7 q9 q10
                                 let q12 := Slot.mu s - y
                                 let q13 := max q12 0
                                 let q14 := Slot.t s * Slot.ell s
                                 let q15 := Tropic.Step.zero q7
                                 let q16 := Tropic.Op.sub q7 q13 q15
                                 let q17 := Tropic.Op.sub q7 q9 y
                                 let q18 := HB.ell (Slot.I s)
                                 let q19 := Tropic.Op.sub q7 q10 q18
                                 let q20 := Params.slotCap q2
                                 let q21 := Tropic.Op.sub q7 (Slot.t s) q20
                                 have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q23 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                 let q24 := Tropic.Op.sub q7 q23 (HPrime.log p)
                                 let q25 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q15) (Tropic.fork q7 2 (fun h => q13) (Tropic.fork q7 3
                                                                    (fun h => q12) fun h => y))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q14) fun h => Tropic.Op.sub q7 q13 q12) (Tropic.fork q7 7 (fun h => q17) (Tropic.fork q7 8
                                                                    (fun h => q9) fun h => q19)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q18) fun h => q10) (Tropic.fork q7 12 (fun h => q11) (Tropic.fork q7 13
                                   (fun h => q21) fun h => q20))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => Slot.t s) (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q20) fun h => HPrime.log p)) (Tropic.fork q7 18 (fun h =>
                                   Tropic.Op.inv q7 2) (Tropic.fork q7 19 (fun h => q23) fun h => q24)))) }
                                 have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 4 y 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) (Tropic.Op.subRow q7 q14 y)
                                 have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q25 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q12)
                                 have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
                                 have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 4 y 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (Tropic.Op.subRow q7 q9 y)
                                 have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (@Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _ (@Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _
                                   (@Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q11 _ (@Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) q10 _
                                   (@Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                 have q31 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
                                 have q34 := fun (q32 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q32)
                                 have q35 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Classical.byContradiction q34)
                                 have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                 let q38 := Scale.v q3.u
                                 let q39 := q3.bar
                                 have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q39 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                 have q41 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q39 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q40)
                                 have q42 := Tropic.spot_intro q7 q25 15 (Slot.t s) 23 rfl rfl
                                 have q45 := fun (q43 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                                   (Slot.t s) true q43)
                                 have q48 := fun (q46 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q46)
                                 have q49 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q14 rfl q45 q48
                                 have q50 := Tropic.Mag.ofMul _ _ _ _ q42 _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) rfl q49
                                 let q51 := Tropic.Mag.join q7 q20 q38
                                 have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q51)
                                 have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q25 16 _ 23 rfl rfl) q52
                                 have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q50) _ q53
                                 have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                 have q56 := Tropic.spot_intro q7 q25 16 (Tropic.Step.cost q7 q20) 23 rfl rfl
                                 have q57 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q7 q51)
                                 have q58 := Tropic.spot_intro q7 q25 17 (HPrime.log p) 23 rfl rfl
                                 have q60 := Tropic.spot_intro q7 q25 18 (Tropic.Op.inv q7 2) 23 rfl rfl
                                 have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                 have q62 := Tropic.Lin.rscale _ _ _ _ q60 _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ q61
                                 have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (@Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _
                                   (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) _ q62
                                 have q64 := Tropic.Op.scaleMul _ _ _ q23 _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                                 have q65 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q25 19 q23 23 rfl rfl) _ _ q60 _ _ q64
                                 have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q65 2) _ (@Tropic.Lin.rzTimes q7 q25 _ (@Tropic.Lin.radd q7 q25 q24 _ (@Tropic.spot_intro q7 q25 20 q24 23 rfl rfl) _ _ q58 q23 _
                                   (Tropic.spot_intro q7 q25 19 q23 23 rfl rfl) (@Tropic.Op.subRow q7 q23 _)) 2)
                                 have q67 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q66)
                                 have q70 := fun (q68 : ¬Tropic.Good q7 true false q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) (@Tropic.Step.sign_cover q7 q19 q68))
                                 have q71 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Classical.byContradiction q70)
                                 have q72 := Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot (Nat.pow 23 9)) q71
                                 have q74 := @Iff.mp _ (Tropic.Good q7 true true q24) (Tropic.Op.leSub q7 q23 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                 have q75 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q25 20 q24 23 rfl rfl) q74
                                 have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q75 2
                                 have q79 := fun (q59 : ¬Tropic.Promo q7 true q18 (HPrime.log p)) => have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q58 q59) 2 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ q72 _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q76) :);
                                   (Tropic.Lin.finish q7 q25 true q18 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) 2))) q77 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (@Iff.mp _ _
                                   (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s))) :)
                                 have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
                                 have q81 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q51)
                                 have q82 := Tropic.Mag.weak _ _ _ _ _ _ q58 _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q80 q48) q81
                                 have q83 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q57 _ q82)
                                 have q84 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) _ _ q58 q80 q48 (Tropic.Mag.twoMark q7 q51)
                                 have q87 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                 have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q55 q41 _ (@Tropic.Mag.plus q7 q25 q51 _
                                   (@Tropic.Mag.ofUnit q7 q25 q51 _ (@Tropic.Mag.ofOne q7 q25 _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl))) _ (@Tropic.Mag.plus q7 q25 q51 _ q53 _ q57)) (@Tropic.checked q7 q25 _ 23 rfl rfl)
                                 have q93 := fun (q86 : Tropic.Cmp q7 q8 q9 q18) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q86
                                   (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q51) :); have q89 := (Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.plus _ _ _ _ q84 _ q88) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ q89 (@Tropic.checked q7 q25 _ 23 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q91) :)
                                 have q94 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q93
                                 have q95 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q25 _ q9 _ q30) (Tropic.Pack.spot (Nat.pow 23 10)) q94
                                 have q98 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _
                                   (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18)))
                                 have q100 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Classical.byContradiction q34)
                                 have q104 := fun (q102 : Tropic.Good q7 true true q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) q102)
                                 have q106 := fun (q97 : ¬Tropic.Cmp q7 q8 q19 q10) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) q97 :); have q101 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q99 (Tropic.Pack.spot (Nat.pow 23 10)) q100 :);
                                   (Tropic.Lin.finish q7 q25 true q19 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))
                                      (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q104 :)
                                 have q110 := fun (q107 : Tropic.Good q7 false false q19) => have q108 := (@Iff.mpr _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q10 q18) (Tropic.Step.of_zero _ _ true q107) :);
                                   (@Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) q108 :)
                                 have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (Classical.byContradiction q106) q110 (Tropic.Mag.twoMark q7 q20)
                                 have q114 := fun (q96 : Tropic.Cmp q7 q8 q9 q19) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q96
                                   (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q20) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) (@Tropic.checked q7 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
                                 have q115 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q114
                                 have q119 := fun (q85 : ¬Tropic.Cmp q7 q8 q9 q11) => have q116 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) q85 :); have q117 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 23 9)) q115 (Tropic.Pack.spot (Nat.pow 23 12)) q116 :);
                                   (Tropic.Lin.finish q7 q25 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q117) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q87) :)
                                 have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_z _ _ _ _ q87)
                                   (Tropic.Mag.twoMark q7 q51)
                                 have q124 := fun (q121 : Tropic.Good q7 false false q11) => have q122 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q121) :);
                                   (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q122 :)
                                 have q128 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ hs))
                                 have q129 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q25 13 q21 23 rfl rfl) q128
                                 have q133 := fun (q126 : ¬Tropic.Promo q7 true (Slot.t s) q20) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q25 _ _ _
                                   (@Tropic.Lin.radd q7 q25 q21 _ (@Tropic.spot_intro q7 q25 13 q21 23 rfl rfl) q20 _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) _ _ q42 (@Tropic.Op.subRow q7 _ q20))) _ q130 :);
                                   (Tropic.Lin.finish q7 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
                                      (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 23 13))))) q131 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                 have q134 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q133)
                                 have q135 := Tropic.Mag.weak _ _ _ q8 _ _ q42 _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q134 q45 (Tropic.Mag.twoMark q7 q51)
                                 have q139 := fun (q36 : Tropic.Cmp q7 q8 q11 q14) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) q36 q124
                                   (Tropic.Mag.twoMark q7 q51) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q120) _ (Tropic.Mag.plus _ _ _ _ q125 _ q135) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ (Tropic.Mag.plus _ _ _ _ q83 _ q136) (@Tropic.checked q7 q25 _ 23 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q91) :)
                                 have q140 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) q139
                                 have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q140
                                 have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q31) _ q141
                                 have q145 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q16 _ (@Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) q15 _ (@Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q13 _
                                   (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q15)))
                                 have q146 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                 have q147 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q146
                                 have q148 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) (Tropic.Op.maxY q7 q12 q15)
                                 have q149 := Tropic.Lin.plus q7 q25 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q147 (Tropic.Pack.spot (Nat.pow 23 0)) q148
                                 have q151 := fun (q144 : ¬Tropic.Good q7 true false q13) => Tropic.Lin.finish q7 q25 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q149) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q144
                                 have q153 := fun (q143 : Tropic.Promo q7 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q143 (Classical.byContradiction q151)
                                 have q154 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) q153
                                 have q157 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q9 y) (@And.right _ _ hy)
                                 have q158 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 7 q17 23 rfl rfl) q157
                                 have q159 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Classical.byContradiction q70)
                                 have q160 := Tropic.Lin.plus q7 q25 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q158 (Tropic.Pack.spot (Nat.pow 23 9)) q159
                                 have q164 := fun (q162 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q9 q10) q162)
                                 have q166 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q13 q12)) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q25 6 _ 23 rfl rfl) q5 :);
                                   have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q155 :); have q161 := (Tropic.Lin.plus _ _ _ _ _ q142 _
                                   (Tropic.Lin.plus _ _ _ _ _ q156 _ q160) :); (Tropic.Lin.finish q7 q25 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                                                  (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) q161 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q164 :)
                                 have q167 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q124
                                 have q168 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q7 q12 q15 q167)
                                 have q169 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) q168
                                 have q170 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                 have q171 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q170
                                 have q172 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q169
                                 have q173 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q15)
                                 have q174 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q173) _ q172
                                 have q182 := fun (q1 : ¬AlmostLE q4 (Slot.mu s) y) => have q177 := (fun (q176 : ¬Tropic.Cmp q7 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q176) :); have q180 := (fun
                                   (q175 : Tropic.Good q7 true true q13) => have q178 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q151) q175 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) q41 q178 :) :);
                                   (Tropic.Lin.finish q7 q25 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                      (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 23 0))))) q174 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q180 :)
                                 exact Classical.byContradiction q182)), ← u.ey₂_eq hs hp hy,
    Hom.preimage_image, Hom.preimage_image]
  have e : z.onDouble p (z.ev s y).ker = (z.ey₂ s p y).ker := by
    rw [← Sub.zone_inj,z.zone_onDouble,(z.ey₂_wide hs hp hy).2]
  rw [sup_comm,z.onDouble_sup hp (by rw [e]; exact (u.kernel_eye hs hp hy).1.symm),e,sup_comm]
  rfl

end Sync

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)

/-- Bound this height from below to obtain `GainLaw`.
Inside upper-cut reading, the preimage by evaluation of lower-cut target. -/
def guard (s y) :=
  (z.ev s y).preimage (z.restrict b.L s.mu) ⊓ z.restrict b.U y

theorem guard_gen {s y A} (hs : z.Live s) (hy : z.Width y)
    (t : z.Pass s.mu y A) (f : z.Full A) :
    (z.vx s.mu y A).image (z.restrict b.U s.mu) ⊔ b.guard s y = z.restrict b.U y := by
  have j := b.syncU.vx t
  have i : (z.ev s y).image ((z.vx s.mu y A).image (z.restrict b.U s.mu)) = z.restrict b.U s.mu := by
    refine Sub.eq_of_le_of_dim_ge ((Hom.image_mono _ j).trans (b.syncU.ev hs hy)) ?_
    rw [← Hom.image_comp,z.ev_vx hs t,z.ev_self hs,Hom.comp_id,
      (z.ver_full hs t.cheap f).1.dim_image]
  rw [guard, ← sup_inf_assoc_of_le _ j,inf_eq_right]
  have k := Hom.image_le.mp (b.syncU.ev hs hy)
  rw [← i,Hom.preimage_image,sup_comm] at k
  exact k.trans (sup_le_sup le_rfl (Hom.ker_le_preimage ..))

set_option maxHeartbeats 4000000 in
/-- Pre-quotient single-mask price lower bound, by reduction rebate. -/
theorem guard_floor {s y} (hs : z.Live s) (hy : z.Wide y) :
    z.G.res ((y-s.mu)*s.nu) * b.amount ≤ (1+z.rate)*z.height (b.guard s y).zone := by
  obtain ⟨p,hp⟩ : ∃ p, z.Has p := ⟨_,z.q_mem⟩
  let e := z.step p (y-s.mu)
  have he : z.Seat e := by unfold e; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toParams
                                      let q3 := Params.step q2 p (y - Slot.mu s)
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := q2.toSettings
                                      let q8 := Scale.v q7.sharp
                                      let q9 := Tropic.Step.one q6
                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q8 (hnatCast q7.T) q9) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q7))
                                      have q12 := fun (q4 : Tropic.Good q6 false false (hnatCast q7.T ^ 4)) => have q11 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q7.T ^ 4)) (Tropic.Good q6 false false (hnatCast q7.T))
                                        (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q4 :); (Tropic.Step.cmp_z _ _ _ _ q10 q11 :)
                                      let q13 : (Hy ℝ) := hnatCast q7.n
                                      let q14 := Tropic.Op.inv q6 q13
                                      let q15 : (Hy ℤ) := hnatCast q3
                                      let q16 : (Hy ℝ) := hintCast q15
                                      let q17 := q16 * HPrime.log p
                                      let q18 := q17 / q13
                                      let q19 := HPrime.log p / q13
                                      let q20 := HB.ell (Slot.I s)
                                      have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q22 := max (y - Slot.mu s) 0
                                      let q23 := Tropic.Step.zero q6
                                      let q24 := Tropic.Op.sub q6 q22 q23
                                      let q25 := q22 + q19
                                      let q26 : (Tropic.Basis q6) := { base := 39, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast q7.T ^ 4) (Tropic.fork q6 1 (fun h => q13) fun h => q9))
                                                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h => q16) (Tropic.fork q6 5 (fun h => q16 / q13) fun h => HPrime.log p))) (Tropic.fork q6 9 (Tropic.fork q6 7
                                                                         (fun h => q17) (Tropic.fork q6 8 (fun h => q18) fun h => q19)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => hnatCast q7.T) fun h => Tropic.Op.sub q6 q9 q20)
                                                                         (Tropic.fork q6 12 (fun h => q20) fun h => Tropic.Op.inv q6 2)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => 1 / 2) (Tropic.fork q6 15
                                        (fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) fun h => q24)) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => q23) fun h => q22) (Tropic.fork q6 19 (fun h => q25) fun h =>
                                        Tropic.Op.sub q6 q18 q25))) (Tropic.fork q6 23 (Tropic.fork q6 21 (fun h => y - Slot.mu s) (Tropic.fork q6 22 (fun h => Slot.t s * Slot.ell s) fun h => y)) (Tropic.fork q6 25 (Tropic.fork q6 24
                                        (fun h => Tropic.Op.sub q6 q22 (y - Slot.mu s)) fun h => Tropic.Op.sub q6 (Params.floorWide q2) y) (Tropic.fork q6 26 (fun h => Params.floorWide q2) fun h => Tropic.Op.sub q6
                                        (Params.floorWide q2) q9)))) }
                                      have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl)
                                      have q28 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q27) 5
                                      have q29 := @Iff.mp _ (¬Tropic.Cmp q6 q8 q13 (hnatCast q7.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                                      have q30 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q26 1 q13 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 39 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q29)
                                      have q31 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q30)
                                      let q32 := Tropic.Step.two q6
                                      have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q32 (Scale.v q7.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q7))
                                      have q34 := Tropic.Step.cmp_link q6 q8 (Scale.v q7.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G q7))) (Tropic.Step.cmp_z _ _ _ _ q33)
                                      have q36 := Tropic.spot_intro q6 q26 6 (HPrime.log p) 39 rfl rfl
                                      have q41 := Tropic.spot_intro q6 q26 13 (Tropic.Op.inv q6 2) 39 rfl rfl
                                      have q42 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                      have q43 := Tropic.Lin.rscale _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) _ _ q42
                                      have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 11 _ 39 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 12 q20 39 rfl rfl) q9 _
                                        (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) (@Tropic.Op.subRow q6 q9 q20))) _ q43
                                      have q45 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
                                      have q46 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q26 14 (1 / 2) 39 rfl rfl) _ _ q41 _ _ q45
                                      have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q46 2) _ (@Tropic.Lin.rzTimes q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 15 _ 39 rfl rfl) _ _ q36 _ _
                                        (Tropic.spot_intro q6 q26 14 (1 / 2) 39 rfl rfl) (@Tropic.Op.subRow q6 _ _)) 2)
                                      have q48 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q47)
                                      have q52 := fun (q50 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q20)) => @Iff.mp (q20 < 1) _ (Tropic.Op.ltNot q6 q20 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q20)
                                        (@Tropic.Step.sign_cover q6 _ q50))
                                      have q53 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q26 11 _ 39 rfl rfl) (Classical.byContradiction q52)
                                      have q54 := Tropic.spot_intro q6 q26 15 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 39 rfl rfl
                                      have q55 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                      have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q54 q55) 2
                                      have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) q53 _ q56
                                      have q60 := fun (q40 : ¬Tropic.Promo q6 true q20 (HPrime.log p)) => have q49 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q40) 2 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q49) _ q57 :);
                                        (Tropic.Lin.finish q6 q26 true q20 true (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.spot_intro q6 q26 12 q20 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 13)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 39 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) 2))) q58 0 (@Tropic.checked q6 q26 _ 39 rfl rfl)
                                           (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q23 q20) (@HB.ell_pos _)) :)
                                      have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
                                      have q64 := fun (q62 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q23 q20) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q20 true q62)
                                      have q72 := fun (q70 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_z _ _ _ _ q29 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q13 q14 rfl _ _) q70)
                                      have q76 := Tropic.Step.prod_nz q6 (HPrime.log p) q14 q19 (Tropic.Op.divRow q6 (HPrime.log p) q13) (Tropic.Step.cmp_link _ q32 _ _ q61 q64) q72
                                      have q77 := Tropic.Mag.ofMul _ _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 3 q14 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 9 q19 39 rfl rfl) (Tropic.Op.divRow q6 (HPrime.log p) q13) q76
                                      have q78 := Tropic.Mag.ofUnit _ _ q8 _ q77
                                      have q79 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q6 q26 _ (@Tropic.Mag.ofPow q6 q26 _ _ (@Tropic.spot_intro q6 q26 10 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 0 _ 39 rfl rfl) 4 rfl
                                        (@Tropic.Step.cmp_z q6 q8 _ q9 q10)))
                                      have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 17 q23 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q22 39 rfl rfl)
                                        (Tropic.Op.subRow q6 q22 q23)
                                      have q82 := Tropic.Lin.rzPlus _ _ _ q81 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.radd q6 q26 q22 _ (Tropic.spot_intro q6 q26 18 q22 39 rfl rfl) q19 _ (Tropic.spot_intro q6 q26 9 q19 39 rfl rfl) q25 _
                                        (@Tropic.spot_intro q6 q26 19 q25 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 20 _ 39 rfl rfl) q25 _ (@Tropic.spot_intro q6 q26 19 q25 39 rfl rfl) q18 _
                                        (Tropic.spot_intro q6 q26 8 q18 39 rfl rfl) (@Tropic.Op.subRow q6 q18 q25)))
                                      have q83 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23)
                                      have q84 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q26 17 q23 39 rfl rfl) q83
                                      have q85 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q84
                                      have q87 := Tropic.Mag.ofUnit _ _ (Scale.v (Params.d q2)) _ q27
                                      have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 27 _ 39 rfl rfl) q9 _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q26 26 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ q9))) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 11 _ 39 rfl rfl) q20 _
                                        (Tropic.spot_intro q6 q26 12 q20 39 rfl rfl) q9 _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) (@Tropic.Op.subRow q6 q9 q20)))
                                      have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 25 _ 39 rfl rfl) y _ (Tropic.spot_intro q6 q26 23 y 39 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q26 26 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ y)) _ q90
                                      have q96 := fun (q94 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (Params.floorWide q2) q9)) => @Iff.mp (1 < Params.floorWide q2) _ (@Tropic.Op.ltNot q6 q9 _) (@And.left _ _
                                        (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q9) (@Tropic.Step.sign_cover q6 _ q94))
                                      have q97 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q26 27 _ 39 rfl rfl) (Classical.byContradiction q96)
                                      have q98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 27)) q97 (Tropic.Pack.spot (Nat.pow 39 11)) q53
                                      have q99 := Tropic.spot_intro q6 q26 25 (Tropic.Op.sub q6 (Params.floorWide q2) y) 39 rfl rfl
                                      have q100 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Params.floorWide q2) y)) (@Tropic.Op.leSub q6 _ y) (@And.right _ _ hy)
                                      have q101 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q99 q100) _ q98
                                      have q103 := fun (q89 : ¬Tropic.Cmp q6 q32 q20 y) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 23 y 39 rfl rfl) q89 :); have q93 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ true q20 _ q91) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))) q92 :);
                                        (Tropic.Lin.finish q6 q26 true q20 true (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.spot_intro q6 q26 12 q20 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 26))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 11)))))
                                           (Tropic.Lin.plus _ _ _ _ _ q93 _ q101) 0 (@Tropic.checked q6 q26 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q23 q20) (HB.ell_pos (Slot.I s))) :)
                                      have q104 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) q64
                                      have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 23 y 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) (@And.right _ _ (@And.left _ _ hy)) q104 (@Tropic.Mag.rootMark q6 _)
                                      have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 21 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 22 _ 39 rfl rfl) y _
                                        (Tropic.spot_intro q6 q26 23 y 39 rfl rfl) (@Tropic.Op.subRow q6 y _))) _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 24 _ 39 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q26 21 _ 39 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 18 q22 39 rfl rfl) (@Tropic.Op.subRow q6 q22 _)) _ (@Tropic.Lin.rzNeg q6 q26 _ q81))
                                      have q110 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23)
                                      have q111 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q6 q26 17 q23 39 rfl rfl) q110
                                      have q112 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q109) (Tropic.Pack.spot (Nat.pow 39 17)) q111
                                      have q114 := Tropic.spot_intro q6 q26 22 (Slot.t s * Slot.ell s) 39 rfl rfl
                                      have q117 := fun (q115 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q23 (Slot.t s)) (Slot.t_pos s)
                                        (Tropic.Step.sign_cover _ _ q115)
                                      have q120 := fun (q118 : ¬Tropic.Good q6 true false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q23 q20) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q118)
                                      have q121 := Tropic.Step.prod_sign q6 (Slot.t s) q20 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q117) (Classical.byContradiction q120)
                                      have q137 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) (@Tropic.Lin.ofGood q6 q26 _ q9 _ _ _ q54 q55) 2
                                      have q140 := fun (q135 : ¬Tropic.Cmp q6 q32 q9 (HPrime.log p)) => have q136 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q36 q135) 2 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q9 _ (@Tropic.Lin.rzPlus q6 q26 _ q43 _ q47)) _
                                        (Tropic.Lin.plus _ _ _ _ _ q136 _ q137) :); (Tropic.Lin.finish q6 q26 true q9 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 1)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 39 13)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot
                                                                                       (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 39 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) 2))) q138 0 (@Tropic.checked q6 q26 _ 39 rfl rfl)
                                                                                       (Tropic.Step.pos_one q6) :)
                                      have q141 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) _ _ q36 (Classical.byContradiction q140) q34 (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2)))
                                      have q147 := @Iff.mp (Params.fare q2 p q15 ≤ q25) (Tropic.Good q6 true true (Tropic.Op.sub q6 q18 q25)) (Tropic.Op.leSub q6 q18 q25) (@And.right _ _ (@And.right _ _ (@Params.fare_step_trigger q2 p _)))
                                      have q148 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q26 20 _ 39 rfl rfl) q147
                                      have q154 := fun (q152 : ¬Tropic.Good q6 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q60) (Tropic.Step.sign_cover _ _ q152)
                                      have q155 := Tropic.Step.prod_sign q6 q16 (HPrime.log p) q17 rfl false false (@And.left _ _ (@Params.fare_step_trigger q2 p _)) (Classical.byContradiction q154)
                                      have q158 := fun (q156 : ¬Tropic.Good q6 true false q14) => @Iff.mp (q13 > 0) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q23 q13) (@And.left _ _ (@Settings.on_n q7)) (@Iff.mp _ _
                                        (@Tropic.Step.inv_good q6 q13 q14 rfl _ _) (@Tropic.Step.sign_cover q6 q14 q156))
                                      have q159 := Tropic.Step.prod_sign q6 q17 q14 q18 (Tropic.Op.divRow q6 q17 q13) false false q155 (Classical.byContradiction q158)
                                      have q167 := Tropic.spot_intro q6 q26 0 (hnatCast q7.T ^ 4) 39 rfl rfl
                                      have q168 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 5) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 3))))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot
                                        (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
                                        (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 3)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 10)) 4) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 39 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) 4)
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))))))) 39 rfl rfl
                                      have q170 := fun (q1 : ¬Params.Seat q2 q3) => have q35 := (Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 5 _ 39 rfl rfl) q1 q34 :);
                                        have q39 := (fun (q37 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_z q6 (Scale.v (Params.d q2)) (q16 / q13) q9 q1 (@Tropic.Step.prod_left q6 q16 q14 _ (@Tropic.Op.divRow q6 q16 q13) q37) :);
                                        have q65 := (Tropic.Step.prod_nz q6 q16 (HPrime.log p) q17 rfl q39 (Tropic.Step.cmp_link _ q32 _ _ q61 q64) :); have q66 := (Tropic.Mag.ofMul _ _ _ _
                                        (Tropic.spot_intro q6 q26 4 q16 39 rfl rfl) _ _ q36 _ _ (Tropic.spot_intro q6 q26 7 q17 39 rfl rfl) rfl q65 :); have q67 := (Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q66) :);
                                        have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 q8 _ (@Tropic.Mag.ofMul q6 q26 q16 _ (@Tropic.spot_intro q6 q26 4 q16 39 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 39 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q26 5 _ 39 rfl rfl) (@Tropic.Op.divRow q6 q16 q13) (@Tropic.Step.cmp_z q6 _ _ q9 q1))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q67) :); have q69 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q28 _ q31) _ q68 :); have q73 := (Tropic.Step.prod_nz _ q17 _ q18 (Tropic.Op.divRow q6 q17 q13) q65 q72 :); have q74 := (Tropic.Mag.ofMul _ _ _ _
                                        (Tropic.spot_intro q6 q26 7 q17 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 39 rfl rfl) _ _ (Tropic.spot_intro q6 q26 8 q18 39 rfl rfl) (Tropic.Op.divRow q6 q17 q13) q73 :);
                                        have q75 := (Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q74) :); have q88 := (Tropic.Mag.ofUnit _ _ (Scale.v (Params.d q2)) _ (@Tropic.Mag.ofMul q6 q26 q16 _
                                        (Tropic.spot_intro q6 q26 4 q16 39 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 5 _ 39 rfl rfl) (@Tropic.Op.divRow q6 q16 q13)
                                        (@Tropic.Step.cmp_z q6 _ _ q9 q1)) :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.ofUnit q6 q26 _ _ (Tropic.Mag.negUnit _ _ _ q66)) :); have q107 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q87 _ q88) _ q106 :); have q144 := (fun (q86 : Tropic.Cmp q6 q32 q18 q24) => have q124 := (fun (q122 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q22 (y - Slot.mu s))) =>
                                        Tropic.Step.cmp_link _ _ _ _ q86 q73 (Tropic.Op.maxComp q6 (y - Slot.mu s) q23 q122) :); have q125 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q124) :);
                                        have q126 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q26 24 _ 39 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 22))
                                        (Tropic.Lin.ofGood _ _ _ q24 false _ _ q114 q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))) q126 :); have q131 := (fun (q129 : Tropic.Good q6 true true q24) =>
                                        have q130 := (Tropic.Step.sign_zero _ q24 (Tropic.Op.maxY q6 (y - Slot.mu s) q23) q129 :); (Tropic.Step.cmp_link _ _ _ _ q86 q73 q130 :) :); have q133 := (fun (q108 : ¬Tropic.Cmp q6 q32 q24 y) =>
                                        have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 23 y 39 rfl rfl) q108 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 39 23))) q113 _ q127 :); (Tropic.Lin.finish q6 q26 true q24 true (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.spot_intro q6 q26 16 q24 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))))
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))))) (Tropic.Pack.spot (Nat.pow 39 17)))
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))))))
                                        (Tropic.Lin.plus _ _ _ _ _ q112 _ q128) 0 (@Tropic.checked q6 q26 _ 39 rfl rfl) q131 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 39 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q26 23 y 39 rfl rfl) (Classical.byContradiction q133) (Tropic.Step.cmp_link _ _ _ _ q86 q73) (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :);
                                        have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (Tropic.Mag.negUnit _ _ _ q74)) _ (@Tropic.Mag.weak q6 q26 _ q32 q18 _
                                        (Tropic.spot_intro q6 q26 8 q18 39 rfl rfl) q24 _ (Tropic.spot_intro q6 q26 16 q24 39 rfl rfl) q86 q73 (@Tropic.Mag.twoMark q6 _))) _ (Tropic.Mag.plus _ _ _ _ q134 _ q141) :);
                                        have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 5 _ 39 rfl rfl) q1 q34 _ (Tropic.Mag.plus _ _ _ _ q107 _ q142)
                                        (@Tropic.checked q6 q26 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 16 q24 39 rfl rfl) q144 :);
                                        have q161 := (fun (q151 : Tropic.Good q6 true true q18) => Tropic.Step.prod_nz _ q17 _ _ (Tropic.Op.divRow q6 q17 q13) q65 q72 (Tropic.Step.sign_zero _ _ q159 q151) :); have q163 := (fun
                                        (q80 : ¬Tropic.Cmp q6 q32 q18 q19) => have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 9 q19 39 rfl rfl) q80 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 39 9))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 39 16))) q145 _ q149 :); (Tropic.Lin.finish q6 q26 true q18 true (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.spot_intro q6 q26 8 q18 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))))
                                        (Tropic.Lin.plus _ _ _ _ _ q85 _ q150) 0 (@Tropic.checked q6 q26 _ 39 rfl rfl) q161 :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 8 q18 39 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q26 9 q19 39 rfl rfl) (Classical.byContradiction q163) q73 (Tropic.Mag.twoMark q6 q8) :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q26 q8 _
                                        (@Tropic.Mag.strong q6 q26 q8 q8 q9 _ (Tropic.spot_intro q6 q26 2 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 10 _ 39 rfl rfl) q10 q34) 4) _ q164 :); have q166 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q75 _ q78) _ (Tropic.Mag.plus _ _ _ _ q79 _ q165) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ q167 _ _ (Tropic.spot_intro q6 q26 1 q13 39 rfl rfl) q29 q12 _
                                        (Tropic.Mag.plus _ _ _ _ q69 _ q166) q168 :); (Tropic.Mag.finish _ _ q169 :)
                                      exact Classical.byContradiction q170)
  rw [Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toParams
                         let q3 := q2.toSettings
                         let q4 := q3.G
                         let q5 := y - Slot.mu s
                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                         let q8 := Scale.v q3.u
                         let q9 := q3.bar
                         let q10 := Tropic.Step.one q7
                         have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                         let q12 := Scale.v q3.r
                         have q13 := Tropic.Step.cmp_link q7 q12 q9 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
                         let q15 := Tropic.Step.two q7
                         let q16 := HB.ell (Slot.I s)
                         let q17 := max q5 0
                         let q18 := Tropic.Step.zero q7
                         let q19 := Tropic.Op.sub q7 q17 q18
                         let q20 := Scale.v q3.h
                         let q21 := Scale.v q4
                         let q22 := Params.floorWide q2
                         let q23 := Tropic.Op.sub q7 q22 y
                         let q24 := Tropic.Op.sub q7 q10 q16
                         let q25 := Tropic.Op.sub q7 q17 q5
                         let q26 := Slot.t s * Slot.ell s
                         let q27 := Params.slotCap q2
                         let q28 := Tropic.Op.sub q7 (Slot.t s) q27
                         let q29 := Scale.v (Params.d q2)
                         let q30 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q5) fun h => y)) (Tropic.fork q7 3 (fun h =>
                                                            q19) (Tropic.fork q7 4 (fun h => q9) fun h => q20))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q20) (Tropic.fork q7 7 (fun h => q21) fun h =>
                                                            Tropic.Step.cost q7 q21)) (Tropic.fork q7 9 (fun h => q23) (Tropic.fork q7 10 (fun h => q22) fun h => q24)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                           q16) (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 q22 q10) fun h => q25)) (Tropic.fork q7 15 (fun h => q17) (Tropic.fork q7 16 (fun h => q18) fun h => q26))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q28)
                           (Tropic.fork q7 19 (fun h => q27) fun h => Slot.t s)) (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => Tropic.Step.cost q7 q27) fun h => Tropic.Step.cost q7 q22) (Tropic.fork q7 23 (fun h => q29) fun h =>
                           Tropic.Step.cost q7 q29)))) }
                         have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 11 q24 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q16 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) (Tropic.Op.subRow q7 q10 q16)
                         have q32 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q30 _ _ (@Tropic.spot_intro q7 q30 13 _ 27 rfl rfl) q10 _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) q22 _ (@Tropic.spot_intro q7 q30 10 q22 27 rfl rfl)
                           (@Tropic.Op.subRow q7 q22 q10))
                         have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q32
                         have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 9 _ 27 rfl rfl) y _ (@Tropic.spot_intro q7 _ 2 y 27 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 10 _ 27 rfl rfl)
                           (@Tropic.Op.subRow q7 _ y)) _ q33
                         have q37 := @Iff.mp _ (Tropic.Good q7 true true q23) (Tropic.Op.leSub q7 q22 y) (@And.right _ _ hy)
                         have q38 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q30 9 q23 27 rfl rfl) q37
                         have q41 := fun (q39 : ¬Tropic.Good q7 true false q24) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q7 q16 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q16) (@Tropic.Step.sign_cover q7 q24 q39))
                         have q42 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q30 11 q24 27 rfl rfl) (Classical.byContradiction q41)
                         have q45 := fun (q43 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q22 q10)) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q7 q10 q22) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                           (@Tropic.Op.leSub q7 q22 q10) (@Tropic.Step.sign_cover q7 _ q43))
                         have q46 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q30 13 _ 27 rfl rfl) (Classical.byContradiction q45)
                         have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q42 (Tropic.Pack.spot (Nat.pow 27 13)) q46
                         have q48 := Tropic.Lin.plus q7 q30 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q38 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 13))) q47
                         have q50 := fun (q14 : ¬Tropic.Cmp q7 q15 q16 y) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) q14 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                           (Tropic.Lin.ofZero _ _ true q16 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q35 :);
                           (Tropic.Lin.finish q7 q30 true q16 true (Tropic.Pack.spot (Nat.pow 27 12)) (@Tropic.spot_intro q7 _ 12 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q48) 0 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                              (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q18 q16) (@HB.ell_pos _)) :)
                         have q53 := fun (q51 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q18 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q16 true q51)
                         have q54 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q53
                         let q55 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q21 q29) q12
                         let q56 := Tropic.Mag.join q7 q55 q20
                         have q57 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q56)
                         have q58 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q57)
                         have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) (And.right (@And.left _ _ hy)) q54 q58
                         have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 3 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 16 q18 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 15 q17 27 rfl rfl) (Tropic.Op.subRow q7 q17 q18)
                         have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q25 _ (@Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) q5 _ (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) q17 _
                           (@Tropic.spot_intro q7 q30 15 q17 27 rfl rfl) (@Tropic.Op.subRow q7 q17 q5))) _ q61
                         have q63 := Tropic.Lin.ofGood _ _ false q5 true _ _ (Tropic.spot_intro q7 q30 16 q18 27 rfl rfl) rfl
                         have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q62) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q63
                         have q66 := Tropic.spot_intro q7 q30 20 (Slot.t s) 27 rfl rfl
                         have q69 := fun (q67 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q18 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                           (Slot.t s) true q67)
                         have q70 := Tropic.Step.prod_nz q7 (Slot.t s) q16 q26 rfl q69 q53
                         have q71 := Tropic.Mag.ofMul _ _ _ _ q66 _ _ (Tropic.spot_intro q7 q30 12 q16 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 17 q26 27 rfl rfl) rfl q70
                         let q72 := Tropic.Mag.join q7 q56 q27
                         let q73 := Tropic.Mag.join q7 q72 q22
                         have q74 := Tropic.Mag.leftMark q7 q73 q72 q22 (Tropic.Mag.rootMark q7 q73)
                         have q75 := Tropic.Mag.leftMark q7 q73 q55 q20 (Tropic.Mag.leftMark q7 q73 q56 q27 q74)
                         have q76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
                         have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) (And.right (@And.left _ _ hy)) q54 q76
                         have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q71) _ q77
                         have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 21 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q74)
                         have q80 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q27 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                         have q81 := Tropic.spot_intro q7 q30 21 (Tropic.Step.cost q7 q27) 27 rfl rfl
                         have q82 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q30 19 q27 27 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q7 q27) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q73)
                         have q83 := Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q79 _ q82)
                         have q85 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 17 q26 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) (Tropic.Op.subRow q7 y q26)
                         have q86 := Tropic.Lin.rzPlus _ _ _ q85 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.radd q7 q30 q23 _ (Tropic.spot_intro q7 q30 9 q23 27 rfl rfl) y _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) q22 _
                           (@Tropic.spot_intro q7 q30 10 q22 27 rfl rfl) (@Tropic.Op.subRow q7 q22 y)) _ (Tropic.Lin.rzNeg _ _ _ q31))
                         have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzPlus q7 q30 _ q32 _ q62)
                         have q88 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                         have q89 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 16 q18 27 rfl rfl) q88
                         have q90 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q89
                         have q93 := fun (q91 : ¬Tropic.Good q7 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q18 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q91)
                         have q94 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 12 q16 27 rfl rfl) (Classical.byContradiction q93)
                         have q97 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 9 q23 27 rfl rfl) q37
                         have q98 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 11 q24 27 rfl rfl) (Classical.byContradiction q41)
                         have q99 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q97 (Tropic.Pack.spot (Nat.pow 27 11)) q98
                         have q114 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 (Slot.t s) q27) (@And.right _ _ (@And.right _ _ hs))
                         have q115 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q30 18 q28 27 rfl rfl) q114
                         have q119 := fun (q112 : ¬Tropic.Promo q7 true (Slot.t s) q27) => have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 19 q27 27 rfl rfl) q112 :); have q116 := (Tropic.Lin.plus _ _ _ _
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ _ _
                           (@Tropic.Lin.radd q7 q30 q28 _ (@Tropic.spot_intro q7 q30 18 q28 27 rfl rfl) q27 _ (Tropic.spot_intro q7 q30 19 q27 27 rfl rfl) _ _ q66 (@Tropic.Op.subRow q7 _ q27))) _ q116 :);
                           (Tropic.Lin.finish q7 q30 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 20)) q66 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 19)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) q117 0
                              (@Tropic.checked q7 q30 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q18 (Slot.t s)) (Slot.t_pos s)) :)
                         have q120 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119)
                         have q121 := Tropic.Mag.weak _ _ _ q15 _ _ q66 _ _ (Tropic.spot_intro q7 q30 19 q27 27 rfl rfl) q120 q69 (Tropic.Mag.twoMark q7 q73)
                         have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 4 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
                           (@Tropic.Mag.rightMark q7 q73 _ q12 q75)
                         have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 4 q9 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q13 _ q124
                           (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q126 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                         have q127 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q20 q10) (@Iff.refl _) (And.left (And.right q126))
                         have q128 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl)
                         have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q128) _ (@Tropic.Mag.plus q7 q30 q73 _ (@Tropic.Mag.marked q7 q30 q73 q20 _ (@Tropic.spot_intro q7 q30 6 _ 27 rfl rfl)
                           (@Tropic.Mag.rightMark q7 q73 q55 q20 (Tropic.Mag.leftMark q7 q73 q56 q27 q74))) _ (@Tropic.Mag.weak q7 q30 q73 q15 q20 _ (Tropic.spot_intro q7 q30 5 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 6 _ 27 rfl rfl)
                           (@Tropic.Step.cost_lb q7 q20) (@Tropic.Step.cmp_z q7 q12 q20 q10 q127) (Tropic.Mag.twoMark q7 q73)))
                         have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q20 27 rfl rfl) q127 q13 _ q129 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q132 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
                         have q133 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 8 _ 27 rfl rfl) q132
                         have q134 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q21 q10) (@Iff.refl _) (@And.right _ _ (And.right q126))
                         have q135 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q30 7 q21 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q134)
                           (Tropic.Mag.twoMark q7 q73)
                         have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q128) _ (Tropic.Mag.plus _ _ _ _ q133 _ q135)
                         have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q21 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q126))) q13 _ q136
                           (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q138 := @Iff.mp _ (¬Tropic.Cmp q7 q27 q22 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                         have q139 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q73)
                         have q140 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q30 22 _ 27 rfl rfl) q139
                         have q141 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q22 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                         have q142 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q30 10 q22 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 22 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q141)
                           (Tropic.Mag.twoMark q7 q73)
                         have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q128) _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
                         have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 10 q22 27 rfl rfl) q138 q13 _ q143 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q146 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q29 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                         have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q128) _ (@Tropic.Mag.plus q7 q30 q73 _ (@Tropic.Mag.marked q7 q30 q73 q29 _ (@Tropic.spot_intro q7 q30 24 _ 27 rfl rfl) q76) _
                           (@Tropic.Mag.weak q7 q30 q73 q15 q29 _ (Tropic.spot_intro q7 q30 23 q29 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 24 _ 27 rfl rfl) (@Tropic.Step.cost_lb q7 q29) (@Tropic.Step.cmp_z q7 q22 q29 q10 q146)
                           (Tropic.Mag.twoMark q7 q73)))
                         have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 23 q29 27 rfl rfl) q146 q13 _ q147 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q158 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ q85) _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) q5 _
                           (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) q17 _ (Tropic.spot_intro q7 q30 15 q17 27 rfl rfl) (@Tropic.Op.subRow q7 q17 q5)) _ (@Tropic.Lin.rzNeg q7 q30 _ q61))
                         have q159 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                         have q160 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q30 16 q18 27 rfl rfl) q159
                         have q161 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q158) (Tropic.Pack.spot (Nat.pow 27 16)) q160
                         have q165 := fun (q163 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q18 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q163)
                         have q166 := Tropic.Step.prod_sign q7 (Slot.t s) q16 q26 rfl false false (Classical.byContradiction q165) (Classical.byContradiction q93)
                         have q167 := Tropic.Lin.ofGood _ _ _ q19 false _ _ (Tropic.spot_intro q7 q30 17 q26 27 rfl rfl) q166
                         have q184 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                         have q186 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 4 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
                           (@Tropic.Mag.rightMark q7 q56 _ q12 q57)
                         have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 4 q9 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q13 _ q186
                           (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q188 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q128) _ (@Tropic.Mag.plus q7 q30 q56 _ (@Tropic.Mag.marked q7 q30 q56 q20 _ (@Tropic.spot_intro q7 q30 6 _ 27 rfl rfl)
                           (@Tropic.Mag.rightMark q7 q56 q55 q20 (Tropic.Mag.rootMark q7 q56))) _ (@Tropic.Mag.weak q7 q30 q56 q15 q20 _ (Tropic.spot_intro q7 q30 5 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 6 _ 27 rfl rfl)
                           (@Tropic.Step.cost_lb q7 q20) (@Tropic.Step.cmp_z q7 q12 q20 q10 q127) (Tropic.Mag.twoMark q7 q56)))
                         have q189 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q20 27 rfl rfl) q127 q13 _ q188 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q191 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q128) _ (@Tropic.Mag.plus q7 q30 q56 _ (@Tropic.Mag.marked q7 q30 q56 q21 _ (@Tropic.spot_intro q7 q30 8 _ 27 rfl rfl)
                           (@Tropic.Mag.leftMark q7 q56 q21 q29 (Tropic.Mag.leftMark _ _ _ _ q57))) _ (@Tropic.Mag.weak q7 q30 q56 q15 q21 _ (Tropic.spot_intro q7 q30 7 q21 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 8 _ 27 rfl rfl)
                           (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q7 q56)))
                         have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 7 q21 27 rfl rfl) q134 q13 _ q191 (@Tropic.checked q7 q30 _ 27 rfl rfl)
                         have q194 := fun (q1 : ¬Scale.Mod q4 q5) => have q150 := (fun (q65 : Tropic.Cmp q7 q15 q5 q25) => have q100 := (Tropic.Step.cmp_link _ _ _ _ q65 (Tropic.Step.cmp_z q7 q21 q5 q10 q1) :);
                           have q101 := (Tropic.Step.of_zero _ q19 true (Tropic.Op.maxComp q7 q5 q18 q100) :); have q102 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 3 q19 27 rfl rfl) q101 :);
                           have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 13)) (@Tropic.Lin.ofGood q7 q30 _ q25 _ _ _ (@Tropic.spot_intro q7 q30 13 _ 27 rfl rfl) (Classical.byContradiction q45)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 3))) q102 :); have q108 := (fun (q105 : Tropic.Good q7 true true q25) => have q106 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxX q7 q5 q18) q105 :);
                           (Tropic.Step.cmp_link _ _ _ _ q65 (Tropic.Step.cmp_z q7 q21 q5 q10 q1) q106 :) :); have q110 := (fun (q84 : ¬Tropic.Cmp q7 q15 q25 q26) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                           (Tropic.spot_intro q7 q30 17 q26 27 rfl rfl) q84 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) q95 :);
                           have q104 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q96) _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) :); (Tropic.Lin.finish q7 q30 true q25 true (Tropic.Pack.spot (Nat.pow 27 14))
                           (Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
                           (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 2)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) q104 0
                           (@Tropic.checked q7 q30 _ 27 rfl rfl) q108 :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 17 q26 27 rfl rfl)
                           (Classical.byContradiction q110) q100 (Tropic.Mag.twoMark q7 q73) :); have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q30 q73 _ (@Tropic.Mag.weak q7 q30 q73 q15 q16 _
                           (Tropic.spot_intro q7 q30 12 q16 27 rfl rfl) y _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) (Classical.byContradiction q50) q53 (Tropic.Mag.twoMark q7 q73)) _ (@Tropic.Mag.weak q7 q30 q73 q15 q5 _
                           (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) q65 (@Tropic.Step.cmp_z q7 q21 q5 q10 q1) (Tropic.Mag.twoMark q7 q73))) _ (Tropic.Mag.plus _ _ _ _ q111 _ q121) :);
                           have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q83 _ q122)
                           (@Tropic.checked q7 q30 _ 27 rfl rfl) :); have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q123 q125) q130 :); have q145 := (Tropic.Mag.joinOut _ _ _ _
                           (Tropic.Mag.joinOut _ _ _ _ q131 q137) q144 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q145 q148) :) :); have q151 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) q150 :); have q155 := (fun (q60 : ¬Tropic.Cmp q7 q15 q5 q19) => have q152 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                           (Tropic.spot_intro q7 q30 3 q19 27 rfl rfl) q60 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q152 :);
                           (Tropic.Lin.finish q7 q30 false q5 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                           (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q153) 0 (@Tropic.checked q7 q30 _ 27 rfl rfl) (Tropic.Step.cmp_z q7 q21 q5 q10 q1) :) :);
                           have q156 := (Tropic.Mag.weak q7 q30 q56 q15 q5 (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q30 3 q19 27 rfl rfl)
                           (Classical.byContradiction q155) (Tropic.Step.cmp_z q7 q21 q5 q10 q1) (Tropic.Mag.twoMark q7 q56) :); have q170 := (fun (q168 : ¬Tropic.Good q7 false false q25) => Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q155) (Tropic.Step.cmp_z q7 q21 q5 q10 q1) (Tropic.Op.maxComp q7 q5 q18 q168) :); have q171 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q170) :);
                           have q172 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q30 14 q25 27 rfl rfl) q171 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 17)) q167 (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 14))) q172 :); have q178 := (fun (q175 : Tropic.Good q7 true true q19) => have q176 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxY q7 q5 q18) q175 :); (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q155) (Tropic.Step.cmp_z q7 q21 q5 q10 q1) q176 :) :); have q180 := (fun (q157 : ¬Tropic.Cmp q7 q15 q19 y) => have q162 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                           (Tropic.spot_intro q7 q30 2 y 27 rfl rfl) q157 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q162 _ q173 :); (Tropic.Lin.finish q7 q30 true q19 true
                           (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q30 3 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot
                           (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 15))))))) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q174) 0 (@Tropic.checked q7 q30 _ 27 rfl rfl) q178 :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q155) (Tropic.Step.cmp_z q7 q21 q5 q10 q1) :); have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 3 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 2 y 27 rfl rfl)
                           (Classical.byContradiction q180) q181 (Tropic.Mag.twoMark q7 q56) :); have q183 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q156 _ q182) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q7 q30 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q5 27 rfl rfl) q1 q13 _ q183 q184 :); have q190 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q185 q187) q189 :);
                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q190 q192) :)
                         exact Classical.byContradiction q194)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := z.toParams
                                                                     let q3 := q2.toSettings
                                                                     let q4 := q3.G
                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                     let q7 := Scale.v q3.u
                                                                     let q8 := q3.bar
                                                                     let q9 := Tropic.Step.one q6
                                                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                     let q11 := Scale.v q3.r
                                                                     have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                     let q14 := Tropic.Step.two q6
                                                                     let q15 := HB.ell (Slot.I s)
                                                                     let q16 := Slot.t s * Slot.ell s
                                                                     let q17 := (Slot.a s)⁻¹
                                                                     let q18 := Slot.mu s / Slot.a s
                                                                     let q19 := Params.slotCap q2
                                                                     let q20 := Tropic.Op.sub q6 (Slot.nu s) q18
                                                                     let q21 := Scale.v q3.h
                                                                     let q22 := Params.floorWide q2
                                                                     let q23 := Scale.v (Params.d q2)
                                                                     let q24 := Tropic.Op.sub q6 q22 y
                                                                     let q25 := Tropic.Op.sub q6 q22 q9
                                                                     let q26 := Tropic.Op.sub q6 q17 q19
                                                                     let q27 := Tropic.Op.sub q6 (Slot.t s) q19
                                                                     let q28 := Slot.mu s / Slot.b s
                                                                     let q29 := Tropic.Op.sub q6 q28 (Slot.nu s)
                                                                     let q30 := HB.b (Slot.I s)
                                                                     let q31 := HB.a (Slot.I s)
                                                                     let q32 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h =>
                                                                                                        Slot.nu s) fun h => y)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Slot.t s) fun h => q15) (Tropic.fork q6 5 (fun h => q16) fun h =>
                                                                                                        q17))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 9
                                                                                                        (fun h => q19) fun h => q20)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q8) fun h => q21) (Tropic.fork q6 13 (fun h =>
                                                                                                        Tropic.Step.cost q6 q21) fun h => Scale.v q4)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6
                                                                       (Scale.v q4)) (Tropic.fork q6 16 (fun h => q22) fun h => Tropic.Step.cost q6 q22)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => q23) fun h => Tropic.Step.cost q6 q23)
                                                                       (Tropic.fork q6 20 (fun h => q24) fun h => q25))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => Tropic.Op.sub q6 q9 q15) fun h => q26)
                                                                       (Tropic.fork q6 24 (fun h => q27) fun h => q29)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q28) fun h => Tropic.Op.sub q6 q30 q31) (Tropic.fork q6 28 (fun h =>
                                                                       q31) fun h => q30)))) }
                                                                     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q32 21 q25 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q32 16 q22 27 rfl rfl) (Tropic.Op.subRow q6 q22 q9)
                                                                     have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 22 _ 27 rfl rfl) q15 _ (@Tropic.spot_intro q6 q32 4 q15 27 rfl rfl) q9 _
                                                                       (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) (@Tropic.Op.subRow q6 q9 q15))
                                                                     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ q34
                                                                     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 20 _ 27 rfl rfl) y _ (@Tropic.spot_intro q6 _ 2 y 27 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 _ 16 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ y)) _ q35
                                                                     have q39 := @Iff.mp _ (Tropic.Good q6 true true q24) (Tropic.Op.leSub q6 q22 y) (@And.right _ _ hy)
                                                                     have q40 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q32 20 q24 27 rfl rfl) q39
                                                                     have q43 := fun (q41 : ¬Tropic.Good q6 true false q25) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q6 q9 q22) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub q6 q22 q9) (@Tropic.Step.sign_cover q6 q25 q41))
                                                                     have q44 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q32 21 q25 27 rfl rfl) (Classical.byContradiction q43)
                                                                     have q47 := fun (q45 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q6 q15 q9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub q6 q9 q15) (@Tropic.Step.sign_cover q6 _ q45))
                                                                     have q48 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q32 22 _ 27 rfl rfl) (Classical.byContradiction q47)
                                                                     have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 21)) q44 (Tropic.Pack.spot (Nat.pow 27 22)) q48
                                                                     have q50 := Tropic.Lin.plus q6 q32 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q40 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21))
                                                                       (Tropic.Pack.spot (Nat.pow 27 22))) q49
                                                                     have q52 := fun (q13 : ¬Tropic.Cmp q6 q14 q15 y) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 2 y 27 rfl rfl) q13 :);
                                                                       have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q37 :);
                                                                       (Tropic.Lin.finish q6 q32 true q15 true (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro q6 _ 4 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 27 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 0)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot
                                                                          (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q50) 0
                                                                          (@Tropic.checked q6 q32 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q15) (@HB.ell_pos _)) :)
                                                                     let q54 := Tropic.Step.zero q6
                                                                     have q56 := fun (q53 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q54 q15) (HB.ell_pos (Slot.I s))
                                                                       (Tropic.Step.of_zero q6 q15 true q53)
                                                                     have q57 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q56
                                                                     let q58 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q11) q21) q19) q22
                                                                     have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q58)
                                                                     have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
                                                                     have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                                                     have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 2 y 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) (And.right (@And.left _ _ hy)) q57 q61
                                                                     have q65 := fun (q63 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q54 (Slot.t s))
                                                                       (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q63)
                                                                     have q66 := Tropic.Step.prod_nz q6 (Slot.t s) q15 q16 rfl q65 q56
                                                                     have q67 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 4 q15 27 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q32 5 q16 27 rfl rfl) rfl q66
                                                                     have q68 := Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.ofUnit _ _ q58 _ q67)
                                                                     have q71 := fun (q69 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q54 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                       (@Tropic.Step.inv_good q6 q31 q17 rfl _ _) (@Tropic.Step.of_zero q6 q17 _ q69))
                                                                     have q72 := Tropic.Step.prod_nz q6 q16 q17 q18 (Tropic.Op.divRow q6 q16 q31) q66 q71
                                                                     have q73 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 5 q16 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) (Tropic.Op.divRow q6 q16 q31) q72
                                                                     have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 8 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q58 _ q19 q59)
                                                                     have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q19 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                     have q76 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q19)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q58)
                                                                     have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q74 2) _ (Tropic.Mag.times _ _ _ _ q76 2)
                                                                     have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q73) _ q77
                                                                     have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 4 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 2 y 27 rfl rfl) (Classical.byContradiction q52) q56
                                                                       (Tropic.Mag.twoMark q6 q58)
                                                                     have q80 := Tropic.spot_intro q6 q32 1 (Slot.nu s) 27 rfl rfl
                                                                     have q82 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 q20 _ (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) q18 _
                                                                       (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) _ _ q80 (@Tropic.Op.subRow q6 _ q18)))
                                                                     have q87 := @Iff.mp _ (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q17 q19) (@And.left _ _ (@And.right _ _ hs))
                                                                     have q88 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q32 23 q26 27 rfl rfl) q87
                                                                     have q93 := fun (q91 : Tropic.Good q6 true true q17) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q54 q31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                       (@Tropic.Step.inv_good q6 q31 q17 rfl _ _) q91)
                                                                     have q95 := fun (q85 : ¬Tropic.Promo q6 true q17 q19) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q85 :);
                                                                       have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) q88 :);
                                                                       have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ q17 _ (@Tropic.Lin.radd q6 q32 q26 _ (@Tropic.spot_intro q6 q32 23 q26 27 rfl rfl) q19 _
                                                                       (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q17 _ (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) (@Tropic.Op.subRow q6 q17 q19))) _ q89 :);
                                                                       (Tropic.Lin.finish q6 q32 true q17 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))))) q90 0 (@Tropic.checked q6 q32 _ 27 rfl rfl) q93 :)
                                                                     have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                                                                     have q97 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q96 q71 (Tropic.Mag.twoMark q6 q58)
                                                                     have q100 := @Iff.mp _ (Tropic.Good q6 true true q27) (Tropic.Op.leSub q6 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
                                                                     have q101 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q32 24 q27 27 rfl rfl) q100
                                                                     have q105 := fun (q98 : ¬Tropic.Cmp q6 q14 (Slot.t s) q19) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q98 :);
                                                                       have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) q101 :);
                                                                       have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ _ _ (@Tropic.Lin.radd q6 q32 q27 _ (@Tropic.spot_intro q6 q32 24 q27 27 rfl rfl) q19 _
                                                                       (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) (@Tropic.Op.subRow q6 _ q19))) _ q102 :);
                                                                       (Tropic.Lin.finish q6 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q103 0 (@Tropic.checked q6 q32 _ 27 rfl rfl) (@Iff.mp _ _
                                                                       (Tropic.Op.ltNot q6 q54 (Slot.t s)) (Slot.t_pos s)) :)
                                                                     have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl)
                                                                       (Classical.byContradiction q105) q65 (Tropic.Mag.twoMark q6 q58)
                                                                     have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 11 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                       (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q58 _ q11 q60)
                                                                     have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 11 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (@Params.gaps_d q2))) q12 _ q111 (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                     have q113 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                     have q114 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q21 q9) (@Iff.refl _) (And.left (And.right q113))
                                                                     have q115 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl)
                                                                     have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ (@Tropic.Mag.plus q6 q32 q58 _ (@Tropic.Mag.marked q6 q32 q58 q21 _
                                                                       (@Tropic.spot_intro q6 q32 13 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q58 _ q21 (Tropic.Mag.leftMark _ _ _ _ q59))) _ (@Tropic.Mag.weak q6 q32 q58 q14 q21 _
                                                                       (Tropic.spot_intro q6 q32 12 q21 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 13 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q21) (@Tropic.Step.cmp_z q6 q11 q21 q9 q114)
                                                                       (Tropic.Mag.twoMark q6 q58)))
                                                                     have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 12 q21 27 rfl rfl) q114 q12 _ q116
                                                                       (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                     have q119 := Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q6 q32 14 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 15 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                       (@Tropic.Step.cmp_z q6 q21 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q113)))) (Tropic.Mag.twoMark q6 q58)
                                                                     have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q32 q58 _ _ (@Tropic.spot_intro q6 q32 15 _ 27 rfl rfl) (@Tropic.Mag.leftMark q6 q58 _ q23
                                                                       (Tropic.Mag.leftMark _ _ _ _ q60))) _ q119
                                                                     have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ q120
                                                                     have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 14 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (And.right q113))) q12 _ q121 (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                     have q123 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q22 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                     have q124 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q58 _ q22 (Tropic.Mag.rootMark q6 q58))
                                                                     have q125 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                     have q126 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q32 16 q22 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 17 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q22)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q58)
                                                                     have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ (Tropic.Mag.plus _ _ _ _ q124 _ q126)
                                                                     have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 16 q22 27 rfl rfl) q123 q12 _ q127
                                                                       (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                     have q130 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                     have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ (@Tropic.Mag.plus q6 q32 q58 _ (@Tropic.Mag.marked q6 q32 q58 q23 _
                                                                       (@Tropic.spot_intro q6 q32 19 _ 27 rfl rfl) q61) _ (@Tropic.Mag.weak q6 q32 q58 q14 q23 _ (Tropic.spot_intro q6 q32 18 q23 27 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 q32 19 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q23) (@Tropic.Step.cmp_z q6 q22 q23 q9 q130) (Tropic.Mag.twoMark q6 q58)))
                                                                     have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 18 q23 27 rfl rfl) q130 q12 _ q131
                                                                       (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                     have q142 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q6 q32 _ (@Tropic.Lin.radd q6 q32 q29 _ (@Tropic.spot_intro q6 q32 25 q29 27 rfl rfl) _ _ q80 q28 _
                                                                       (@Tropic.spot_intro q6 q32 26 q28 27 rfl rfl) (@Tropic.Op.subRow q6 q28 _)) _ (@Tropic.Lin.radd q6 q32 q20 _ (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) q18 _
                                                                       (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) _ _ q80 (@Tropic.Op.subRow q6 _ q18)))
                                                                     have q146 := fun (q144 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q54 (Slot.t s))
                                                                       (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q144)
                                                                     have q149 := fun (q147 : ¬Tropic.Good q6 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q54 q15) (HB.ell_pos (Slot.I s))
                                                                       (Tropic.Step.sign_cover _ _ q147)
                                                                     have q150 := Tropic.Step.prod_sign q6 (Slot.t s) q15 q16 rfl false false (Classical.byContradiction q146) (Classical.byContradiction q149)
                                                                     let q151 := Tropic.Op.inv q6 q30
                                                                     have q153 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 27 _ 27 rfl rfl) q31 _
                                                                       (@Tropic.spot_intro q6 q32 28 q31 27 rfl rfl) q30 _ (Tropic.spot_intro q6 q32 29 q30 27 rfl rfl) (@Tropic.Op.subRow q6 q30 q31)))
                                                                     have q156 := fun (q154 : ¬Tropic.Good q6 true false q17) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q54 q31) (HB.a_pos (Slot.I s))
                                                                       (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q31 q17 rfl _ _) (@Tropic.Step.sign_cover q6 q17 q154))
                                                                     have q157 := Iff.mp (Tropic.Step.inv_good q6 q31 q17 rfl true false) (Classical.byContradiction q156)
                                                                     have q158 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q32 28 q31 27 rfl rfl) q157
                                                                     have q161 := fun (q159 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q31)) => Iff.mp (Tropic.Op.ltNot q6 q31 q30) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub q6 q30 q31) (@Tropic.Step.sign_cover q6 _ q159))
                                                                     have q162 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q32 27 _ 27 rfl rfl) (Classical.byContradiction q161)
                                                                     have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 28)) q158 (Tropic.Pack.spot (Nat.pow 27 27)) q162
                                                                     have q165 := fun (q152 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q32 true q30 false (Tropic.Pack.spot (Nat.pow 27 29))
                                                                       (Tropic.spot_intro q6 q32 29 q30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot
                                                                       (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot (Nat.pow 27 27))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q153 _ q163) 0 (@Tropic.checked q6 q32 _ 27 rfl rfl) q152
                                                                     have q166 := Iff.mpr (Tropic.Step.inv_good q6 q30 q151 rfl true false) (Classical.byContradiction q165)
                                                                     have q167 := Tropic.Step.prod_sign q6 q16 q151 q28 (Tropic.Op.divRow q6 q16 q30) false false q150 q166
                                                                     have q168 := fun (q143 : Tropic.Promo q6 false q20 q28) => Tropic.Step.promo_sign _ _ _ _ q143 q167
                                                                     have q169 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 26 q28 27 rfl rfl) q168
                                                                     have q170 := Tropic.Lin.plus _ _ _ _ _ q142 (Tropic.Pack.spot (Nat.pow 27 26)) q169
                                                                     have q171 := @Iff.mp _ (Tropic.Good q6 true true q29) (Tropic.Op.leSub q6 q28 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                                     have q172 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q32 25 q29 27 rfl rfl) q171
                                                                     have q186 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                     have q191 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q134 := (fun (q83 : Tropic.Cmp q6 q14 (Slot.nu s) q18) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q80 _ _
                                                                       (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) q83 (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q58) :); have q107 := (Tropic.Mag.plus _ _ _ _ q84 _
                                                                       (Tropic.Mag.plus _ _ _ _ q97 _ q106) :); have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q32 q58 _ (Tropic.Mag.times _ _ _ _ q76 2) _ q79) _ q107 :);
                                                                       have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q32 q58 _ q68 _ (@Tropic.Mag.plus q6 q32 q58 _ (Tropic.Mag.ofUnit _ _ q58 _ q73) _
                                                                       (Tropic.Mag.times _ _ _ _ q74 2))) _ q108 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ q80 q1 q12 _ q109
                                                                       (@Tropic.checked q6 q32 _ 27 rfl rfl) :); have q118 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q112) q117 :);
                                                                       have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q122) q128 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q132) :) :);
                                                                       have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) q134 :); have q139 := (fun (q81 : ¬Tropic.Cmp q6 q14
                                                                       (Slot.nu s) q20) => have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) q81 :); have q137 := (Tropic.Lin.plus _ _ _ _
                                                                       (Tropic.Pack.spot (Nat.pow 27 7)) q135 (Tropic.Pack.spot (Nat.pow 27 10)) q136 :); (Tropic.Lin.finish q6 q32 false (Slot.nu s) false (Tropic.Pack.spot
                                                                       (Nat.pow 27 1)) q80 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q82 _ q137) 0 (@Tropic.checked q6 q32 _ 27 rfl rfl) (@Tropic.Step.cmp_z q6 _ _ q9 q1) :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ q80 _ _
                                                                       (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) (Classical.byContradiction q139) (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q58) :); have q178 := (fun
                                                                       (q175 : Tropic.Good q6 true false q20) => have q176 := (Tropic.Step.sign_zero _ _ q175 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q18) (@And.right _ _ (Slot.nu_bounds s))) :);
                                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) (@Tropic.Step.cmp_z q6 _ _ q9 q1) q176 :) :); have q180 := (fun (q141 : ¬Tropic.Cmp q6 q14 q20 q18) =>
                                                                       have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) q141 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 27 25))) q172 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q173 :); (Tropic.Lin.finish q6 q32 true q20 false (Tropic.Pack.spot
                                                                       (Nat.pow 27 10)) (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q174) 0
                                                                       (@Tropic.checked q6 q32 _ 27 rfl rfl) q178 :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) (@Tropic.Step.cmp_z q6 _ _ q9 q1) :);
                                                                       have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl)
                                                                       (Classical.byContradiction q180) q181 (Tropic.Mag.twoMark q6 q58) :); have q183 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q106 _ q182) :);
                                                                       have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q140) _ q183 :); have q185 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.plus _ _ _ _ q68 _ q78) _ q184 :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ q80 q1 q12 _ q185 q186 :);
                                                                       have q188 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q112) q117 :); have q189 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ q188 q122) q128 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q132) :)
                                                                     exact Classical.byContradiction q191)), show z.G.res (y-s.mu) = z.G.res (z.fare p e) by
                                                                                         unfold e; (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let q2 := z.toParams
                                                                                                    let q3 := q2.toSettings
                                                                                                    let q4 := q3.G
                                                                                                    let q5 := y - Slot.mu s
                                                                                                    let q6 := Scale.res q4 q5
                                                                                                    let q7 : (Hy ℤ) := hnatCast (Params.step q2 p q5)
                                                                                                    let q8 := Params.fare q2 p q7
                                                                                                    let q9 := Scale.res q4 q8
                                                                                                    have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                    let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                                                                    let q13 := Scale.v q4
                                                                                                    let q14 := Tropic.Step.one q12
                                                                                                    let q16 := Scale.R.val q6
                                                                                                    let q17 := q5 - q16
                                                                                                    let q19 := Tropic.Step.two q12
                                                                                                    let q20 := Scale.R.val q9
                                                                                                    let q21 := Tropic.Op.sub q12 q16 q20
                                                                                                    let q22 := q3.bar
                                                                                                    let q23 := Scale.v q3.h
                                                                                                    let q24 := Tropic.Step.cost q12 q13
                                                                                                    let q25 := q8 - q20
                                                                                                    let q26 : (Hy ℝ) := hintCast q7
                                                                                                    let q27 := HPrime.log p
                                                                                                    let q28 := q26 * q27
                                                                                                    let q29 : (Hy ℝ) := hnatCast q3.n
                                                                                                    let q30 := q28 / q29
                                                                                                    let q31 := max q5 0
                                                                                                    let q32 := Tropic.Op.sub q12 q31 q5
                                                                                                    let q33 := q27 / q29
                                                                                                    let q34 := q31 + q33
                                                                                                    let q35 := Tropic.Op.sub q12 q30 q34
                                                                                                    let q36 : (Hy ℝ) := hintCast (hnatCast e)
                                                                                                    let q37 := Tropic.Op.inv q12 q29
                                                                                                    let q38 := Params.slotCap q2
                                                                                                    let q39 := Params.floorWide q2
                                                                                                    let q40 := Tropic.Op.sub q12 q39 q14
                                                                                                    let q41 := HB.ell (Slot.I s)
                                                                                                    let q42 := Tropic.Op.sub q12 q14 q41
                                                                                                    have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                    let q44 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                                    let q45 := Tropic.Op.sub q12 q44 q27
                                                                                                    let q46 := Tropic.Op.sub q12 q39 y
                                                                                                    let q47 := Tropic.Step.zero q12
                                                                                                    let q48 := Slot.t s * Slot.ell s
                                                                                                    let q49 := Tropic.Op.sub q12 (Slot.t s) q38
                                                                                                    let q50 : (Hy ℝ) := hnatCast q3.T
                                                                                                    let q51 := q50 ^ 4
                                                                                                    let q52 : (Tropic.Basis q12) := { base := 33, env := Tropic.fork q12 21 (Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1
                                                                                                                                        (Tropic.fork q12 0 (fun h => q14) fun h => q5) (Tropic.fork q12 2 (fun h => y) (Tropic.fork q12 3
                                                                                                                                        (fun h => q22) fun h => q23))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 q23)
                                                                                                                                        (Tropic.fork q12 6 (fun h => q13) fun h => q24)) (Tropic.fork q12 8 (fun h => q17) (Tropic.fork q12 9
                                                                                                                                        (fun h => q21) fun h => q20)))) (Tropic.fork q12 15 (Tropic.fork q12 12 (Tropic.fork q12 11 (fun h =>
                                                                                                                                        q16) fun h => q25) (Tropic.fork q12 13 (fun h => q30) (Tropic.fork q12 14 (fun h => q32) fun h => q31)))
                                                                                                                                        (Tropic.fork q12 18 (Tropic.fork q12 16 (fun h => q33) (Tropic.fork q12 17 (fun h => q34) fun h => q35))
                                                                                                                                        (Tropic.fork q12 19 (fun h => Tropic.Op.sub q12 q36 q26) (Tropic.fork q12 20 (fun h => q26) fun h =>
                                                                                                                                        q36))))) (Tropic.fork q12 32 (Tropic.fork q12 26 (Tropic.fork q12 23 (Tropic.fork q12 22 (fun h => q37)
                                                                                                      fun h => q36 / q29) (Tropic.fork q12 24 (fun h => q27) (Tropic.fork q12 25 (fun h => q28) fun h => q38))) (Tropic.fork q12 29
                                                                                                      (Tropic.fork q12 27 (fun h => Tropic.Step.cost q12 q38) (Tropic.fork q12 28 (fun h => q39) fun h => q40)) (Tropic.fork q12 30 (fun h =>
                                                                                                      q42) (Tropic.fork q12 31 (fun h => q41) fun h => Tropic.Op.inv q12 2)))) (Tropic.fork q12 38 (Tropic.fork q12 35 (Tropic.fork q12 33
                                                                                                      (fun h => q44) (Tropic.fork q12 34 (fun h => q45) fun h => q46)) (Tropic.fork q12 36 (fun h => Tropic.Op.sub q12 q31 q47)
                                                                                                      (Tropic.fork q12 37 (fun h => q47) fun h => q48))) (Tropic.fork q12 41 (Tropic.fork q12 39 (fun h => Slot.t s) (Tropic.fork q12 40
                                                                                                      (fun h => q49) fun h => q51)) (Tropic.fork q12 42 (fun h => q29) (Tropic.fork q12 43 (fun h => q50) fun h =>
                                                                                                      Tropic.Op.sub q12 q5 q30))))) }
                                                                                                    have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q52 8 q17 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 11 q16 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) (Tropic.Op.subRow q12 q5 q16)
                                                                                                    have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q52 12 q25 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 10 q20 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 13 q30 33 rfl rfl) (Tropic.Op.subRow q12 q30 q20)
                                                                                                    have q55 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzNeg _ _ _ q54)
                                                                                                    have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 _ q21 _ (@Tropic.spot_intro q12 _ 9 q21 33 rfl rfl) q20 _
                                                                                                      (@Tropic.spot_intro q12 _ 10 q20 33 rfl rfl) q16 _ (@Tropic.spot_intro q12 _ 11 q16 33 rfl rfl) (@Tropic.Op.subRow q12 q16 q20)) _ q55
                                                                                                    have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q52 14 q32 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 15 q31 33 rfl rfl) (Tropic.Op.subRow q12 q31 q5)
                                                                                                    have q58 := Tropic.Lin.rzPlus _ _ _ q57 _ (@Tropic.Lin.rzPlus q12 q52 _ (@Tropic.Lin.radd q12 q52 q31 _
                                                                                                      (Tropic.spot_intro q12 q52 15 q31 33 rfl rfl) q33 _ (@Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) q34 _
                                                                                                      (@Tropic.spot_intro q12 q52 17 q34 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q52 q35 _ (@Tropic.spot_intro q12 q52 18 q35 33 rfl rfl) q34 _
                                                                                                      (@Tropic.spot_intro q12 q52 17 q34 33 rfl rfl) q30 _ (Tropic.spot_intro q12 q52 13 q30 33 rfl rfl) (@Tropic.Op.subRow q12 q30 q34)))
                                                                                                    have q59 := Tropic.Lin.ofZero _ _ false q21 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q58)
                                                                                                    let q63 := Scale.v q3.u
                                                                                                    have q64 := @Iff.mp _ (¬Tropic.Cmp q12 q63 q22 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                    let q65 := Scale.v q3.r
                                                                                                    have q66 := Tropic.Step.cmp_link q12 q65 q22 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q64)
                                                                                                    let q67 := Scale.v (Params.d q2)
                                                                                                    let q68 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12
                                                                                                      (Tropic.Mag.join q12 q67 q65) q23) q13) q63) q38
                                                                                                    have q69 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q68)
                                                                                                    have q70 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q69)
                                                                                                    have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q70)
                                                                                                    have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 3 q22 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q64) q71
                                                                                                    have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 3 q22 33 rfl rfl)
                                                                                                      (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q66 _ q72 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q74 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                    have q75 := @Iff.mp _ (¬Tropic.Cmp q12 q65 q23 q14) (@Iff.refl _) (And.left (And.right q74))
                                                                                                    have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                    have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q76) _ (@Tropic.Mag.plus q12 q52 q68 _
                                                                                                      (@Tropic.Mag.marked q12 q52 q68 q23 _ (@Tropic.spot_intro q12 q52 5 _ 33 rfl rfl) (@Tropic.Mag.rightMark q12 q68 _ q23 q70)) _
                                                                                                      (@Tropic.Mag.weak q12 q52 q68 q19 q23 _ (Tropic.spot_intro q12 q52 4 q23 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q52 5 _ 33 rfl rfl)
                                                                                                      (@Tropic.Step.cost_lb q12 q23) (@Tropic.Step.cmp_z q12 q65 q23 q14 q75) (@Tropic.Mag.twoMark q12 q68)))
                                                                                                    have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 4 q23 33 rfl rfl) q75 q66 _ q77 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q79 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) (@Tropic.Mag.rightMark q12 q68 _ q13
                                                                                                      (Tropic.Mag.leftMark _ _ _ _ q69))
                                                                                                    have q80 := @Iff.mp _ (¬Tropic.Cmp q12 q23 q13 q14) (@Iff.refl _) (@And.right _ _ (And.right q74))
                                                                                                    have q81 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl)
                                                                                                      (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q12 q68)
                                                                                                    have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q76) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
                                                                                                    have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl)
                                                                                                      (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q74))) q66 _ q82 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q84 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q78) q83
                                                                                                    have q85 := Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q76)
                                                                                                    have q87 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q12 q52 _ (@Tropic.Lin.radd q12 q52 _ _
                                                                                                      (@Tropic.spot_intro q12 q52 19 _ 33 rfl rfl) q26 _ (Tropic.spot_intro q12 q52 20 q26 33 rfl rfl) q36 _
                                                                                                      (Tropic.spot_intro q12 q52 21 q36 33 rfl rfl) (@Tropic.Op.subRow q12 q36 q26)))
                                                                                                    have q89 := Tropic.spot_intro q12 q52 19 (Tropic.Op.sub q12 q36 q26) 33 rfl rfl
                                                                                                    have q90 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q36 q26) rfl)
                                                                                                    let q103 := Scale.v q3.sharp
                                                                                                    have q104 := @Iff.mp _ (¬Tropic.Cmp q12 q103 q29 q51) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                                                    have q106 := fun (q102 : Tropic.Good q12 false false q37) => have q105 := (Iff.mp
                                                                                                      (Tropic.Step.inv_good q12 q29 q37 rfl false false) q102 :); (Tropic.Step.cmp_z _ _ _ _ q104 q105 :)
                                                                                                    have q117 := Tropic.spot_intro q12 q52 32 (Tropic.Op.inv q12 2) 33 rfl rfl
                                                                                                    have q118 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                                                                                    have q119 := Tropic.Lin.rscale _ _ _ _ q117 _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ q118
                                                                                                    have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q52 _ (@Tropic.Lin.radd q12 q52 q42 _
                                                                                                      (@Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) q41 _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q14 _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) (@Tropic.Op.subRow q12 q14 q41))) _ q119
                                                                                                    have q121 := Tropic.Op.scaleMul _ _ _ q44 _ _ (Tropic.Op.divRow q12 q14 2) (Tropic.Op.oneRow q12)
                                                                                                    have q122 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q52 33 q44 33 rfl rfl) _ _ q117 _ _ q121
                                                                                                    have q123 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q122 2) _ (@Tropic.Lin.rzTimes q12 q52 _ (@Tropic.Lin.radd q12 q52 q45 _
                                                                                                      (@Tropic.spot_intro q12 q52 34 q45 33 rfl rfl) q27 _ (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) q44 _
                                                                                                      (Tropic.spot_intro q12 q52 33 q44 33 rfl rfl) (@Tropic.Op.subRow q12 q44 q27)) 2)
                                                                                                    have q124 := Tropic.Lin.ofZero _ _ true q41 _ (Tropic.Lin.rzPlus _ _ _ q120 _ q123)
                                                                                                    have q129 := fun (q127 : ¬Tropic.Good q12 true false q42) => @Iff.mp (q41 < 1) _ (Tropic.Op.ltNot q12 q41 q14) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                                      (@Tropic.Op.leSub q12 q14 q41) (@Tropic.Step.sign_cover q12 q42 q127))
                                                                                                    have q130 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) (Classical.byContradiction q129)
                                                                                                    have q131 := @Iff.mp _ (Tropic.Good q12 true true q45) (Tropic.Op.leSub q12 q44 q27) (And.left (HPrime.log_bounds p))
                                                                                                    have q132 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q52 34 q45 33 rfl rfl) q131
                                                                                                    have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 34))) q132 2
                                                                                                    have q134 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 30)) q130 _ q133
                                                                                                    have q137 := fun (q116 : ¬Tropic.Promo q12 true q41 q27) => have q125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) q116 :); have q126 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 24))) q125 2 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q124 _ q126) _ q134 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q41 true (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 32)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 33)) 1)
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 32)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 34)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33)))) 2)))
                                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30))
                                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 34))) 2))) q135 0 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                         (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q47 q41) (@HB.ell_pos _)) :)
                                                                                                    have q138 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q137)
                                                                                                    have q141 := fun (q139 : Tropic.Good q12 false false q41) => @Iff.mp (0 < q41) (¬Tropic.Good q12 true true q41)
                                                                                                      (Tropic.Op.ltNot q12 q47 q41) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q12 q41 true q139)
                                                                                                    have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q19 _ _ q138 q141) (@Tropic.Mag.rightMark q12 q68 _ q63 q69)
                                                                                                    have q147 := @Iff.mp _ (¬Tropic.Cmp q12 q63 q38 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                    have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q76) _ (@Tropic.Mag.plus q12 q52 q68 _
                                                                                                      (@Tropic.Mag.marked q12 q52 q68 q38 _ (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl) (@Tropic.Mag.rightMark q12 q68 _ q38
                                                                                                      (Tropic.Mag.rootMark q12 q68))) _ (@Tropic.Mag.weak q12 q52 q68 q19 q38 _ (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl) (@Tropic.Step.cost_lb q12 q38) (@Tropic.Step.cmp_z q12 q63 q38 q14 q147)
                                                                                                      (Tropic.Mag.twoMark q12 q68)))
                                                                                                    have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) q147 q66 _ q148 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q151 := @Iff.mp _ (¬Tropic.Cmp q12 q38 q39 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                    have q153 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q52 35 q46 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) (Tropic.Op.subRow q12 q39 y)
                                                                                                    have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q52 _ (@Tropic.Lin.radd q12 q52 q40 _
                                                                                                      (@Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) q14 _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q39 _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) (@Tropic.Op.subRow q12 q39 q14))) _ (@Tropic.Lin.rzNeg q12 q52 _
                                                                                                      (@Tropic.Lin.radd q12 q52 q42 _ (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) q41 _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q14 _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) (@Tropic.Op.subRow q12 q14 q41)))
                                                                                                    have q155 := Tropic.Lin.ofZero _ _ true q41 _ (Tropic.Lin.rzPlus _ _ _ q153 _ q154)
                                                                                                    have q158 := @Iff.mp _ (Tropic.Good q12 true true q46) (Tropic.Op.leSub q12 q39 y) (@And.right _ _ hy)
                                                                                                    have q159 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q52 35 q46 33 rfl rfl) q158
                                                                                                    have q162 := fun (q160 : ¬Tropic.Good q12 true false q40) => @Iff.mp (1 < q39) _ (Tropic.Op.ltNot q12 q14 q39) (@And.left _ _
                                                                                                      (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q39 q14) (@Tropic.Step.sign_cover q12 q40 q160))
                                                                                                    have q163 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) (Classical.byContradiction q162)
                                                                                                    have q164 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 29)) q163 (Tropic.Pack.spot (Nat.pow 33 30)) q130
                                                                                                    have q165 := Tropic.Lin.plus q12 q52 true q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 35))) q159 (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 30))) q164
                                                                                                    have q167 := fun (q152 : ¬Tropic.Cmp q12 q19 q41 y) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) q152 :); have q157 := (Tropic.Lin.plus _ _ _ _ _ q155 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 2))) q156 :); (Tropic.Lin.finish q12 q52 true q41 true (Tropic.Pack.spot (Nat.pow 33 31))
                                                                                                                                   (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.Pack.spot (Nat.pow 33 2)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 33 28))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 33 30)) (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 33 35))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 30)))))
                                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q157 _ q165) 0 (@Tropic.checked q12 q52 _ 33 rfl rfl) (@Iff.mp _ _
                                                                                                      (Tropic.Op.ltNot q12 q47 q41) (HB.ell_pos (Slot.I s))) :)
                                                                                                    have q168 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) q141
                                                                                                    have q169 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q70)
                                                                                                    have q170 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@And.left _ _ hy)) q168 q169
                                                                                                    have q173 := @Iff.mp _ (¬Tropic.Cmp q12 q63 q39 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                                    let q174 := Tropic.Mag.join q12 q38 q63
                                                                                                    have q179 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q174)
                                                                                                    have q180 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl) q179
                                                                                                    have q181 := Tropic.Mag.plus _ _ _ _ q180 _ (@Tropic.Mag.weak q12 q52 q174 q19 q38 _ (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl) (@Tropic.Step.cost_lb q12 q38) (@Tropic.Step.cmp_z q12 q63 q38 q14 q147)
                                                                                                      (Tropic.Mag.twoMark q12 q174))
                                                                                                    have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q174 _ q76) _ q181
                                                                                                    have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) q147 q66 _ q182 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q185 := fun (q172 : Tropic.Cmp q12 q19 q39 q41) => have q175 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q172 (Tropic.Step.cmp_z _ _ _ _ q173)
                                                                                                      (Tropic.Mag.twoMark q12 q174) :); have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q52 _ q19 q41 _
                                                                                                      (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q27 _ (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) q138 q141
                                                                                                      (@Tropic.Mag.twoMark q12 _)) _ q175 :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q52 _ q63 q27 _
                                                                                                      (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) q14 _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) (@Tropic.Op.impApp _ _
                                                                                                      (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q19 _ _ q138 q141) (@Tropic.Mag.rightMark q12 _ q38 q63
                                                                                                      (@Tropic.Mag.rootMark q12 _))) _ q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q151 q66 _ q177 (@Tropic.checked q12 q52 _ 33 rfl rfl) :);
                                                                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q178 q183) :)
                                                                                                    have q186 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q185
                                                                                                    have q187 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q52 _ q39 _ q154) (Tropic.Pack.spot (Nat.pow 33 31)) q186
                                                                                                    have q191 := Tropic.Lin.ofZero _ _ true q42 _ (@Tropic.Lin.rzNeg q12 q52 _ (@Tropic.Lin.radd q12 q52 q42 _
                                                                                                      (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) q41 _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q14 _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) (@Tropic.Op.subRow q12 q14 q41)))
                                                                                                    have q195 := fun (q193 : ¬Tropic.Good q12 true false q41) => @Iff.mp (0 < q41) (¬Tropic.Good q12 true true q41)
                                                                                                      (Tropic.Op.ltNot q12 q47 q41) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q193)
                                                                                                    have q196 := Tropic.Lin.ofGood _ _ _ q42 _ _ _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) (Classical.byContradiction q195)
                                                                                                    have q200 := fun (q198 : Tropic.Good q12 true true q42) => @Iff.mp (q41 < 1) _ (Tropic.Op.ltNot q12 q41 q14) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                                      (@Tropic.Op.leSub q12 q14 q41) q198)
                                                                                                    have q202 := fun (q190 : ¬Tropic.Cmp q12 q19 q42 q14) => have q192 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q190 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 0))) q192 (Tropic.Pack.spot (Nat.pow 33 31)) q196 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q42 true (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 0))) (Tropic.Pack.spot (Nat.pow 33 31)))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q197) 0
                                                                                                         (@Tropic.checked q12 q52 _ 33 rfl rfl) q200 :)
                                                                                                    have q206 := fun (q203 : Tropic.Good q12 false false q42) => have q204 := (@Iff.mpr _ (Tropic.Good q12 true true q42)
                                                                                                      (Tropic.Op.leSub q12 q14 q41) (Tropic.Step.of_zero _ _ true q203) :);
                                                                                                      (@Iff.mp (q41 < 1) _ (Tropic.Op.ltNot q12 q41 q14) (Slot.ell_lt s) q204 :)
                                                                                                    have q207 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (Classical.byContradiction q202) q206 (Tropic.Mag.twoMark q12 q38)
                                                                                                    have q210 := fun (q189 : Tropic.Cmp q12 q19 q39 q42) => have q208 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) q189 (Tropic.Step.cmp_z _ _ _ _ q173)
                                                                                                      (Tropic.Mag.twoMark q12 q38) :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q151 q66 _ (Tropic.Mag.plus _ _ _ _ q207 _ q208) (@Tropic.checked q12 q52 _ 33 rfl rfl) :);
                                                                                                      (Tropic.Mag.finish _ _ q209 :)
                                                                                                    have q211 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) q210
                                                                                                    have q214 := fun (q171 : ¬Tropic.Cmp q12 q19 q39 q40) => have q188 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                      (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) q171 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 29)) q188
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 30)) q211 :); (Tropic.Lin.finish q12 q52 false q39 false (Tropic.Pack.spot (Nat.pow 33 28))
                                                                                                                                                     (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                                     (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                                     (Nat.pow 33 28))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                                     (Nat.pow 33 30)) (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                                     (Nat.pow 33 0)))))) (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                                     (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 30))))
                                                                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q187 _ q212) 0 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q173) :)
                                                                                                    have q215 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl)
                                                                                                      (Classical.byContradiction q214) (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.twoMark q12 q68)
                                                                                                    have q217 := Tropic.Lin.rzPlus _ _ _ q153 _ (@Tropic.Lin.rzNeg q12 q52 _ (@Tropic.Lin.radd q12 q52 q40 _
                                                                                                      (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) q14 _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q39 _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) (@Tropic.Op.subRow q12 q39 q14)))
                                                                                                    have q220 := fun (q218 : ¬Tropic.Good q12 true false q14) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q218)
                                                                                                    have q221 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) (Classical.byContradiction q220)
                                                                                                    have q222 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q217) (Tropic.Pack.spot (Nat.pow 33 0)) q221
                                                                                                    have q224 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q12 q52 35 q46 33 rfl rfl) q158
                                                                                                    have q228 := fun (q226 : Tropic.Good q12 true true q40) => @Iff.mp (1 < q39) _ (Tropic.Op.ltNot q12 q14 q39) (@And.left _ _
                                                                                                      (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q39 q14) q226)
                                                                                                    have q230 := fun (q216 : ¬Tropic.Cmp q12 q19 q40 y) => have q223 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) q216 :); have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 2))) q223 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 35))) q224 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q40 true (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 35))
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 28)))))) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 35))))) (Tropic.Lin.plus _ _ _ _ _ q222 _ q225) 0
                                                                                                         (@Tropic.checked q12 q52 _ 33 rfl rfl) q228 :)
                                                                                                    have q234 := fun (q231 : Tropic.Good q12 false false q40) => have q232 := (@Iff.mpr _ (Tropic.Good q12 true true q40)
                                                                                                      (Tropic.Op.leSub q12 q39 q14) (Tropic.Step.of_zero _ _ true q231) :);
                                                                                                      (@Iff.mp (1 < q39) _ (Tropic.Op.ltNot q12 q14 q39) (And.left (Params.gaps_floorWide q2)) q232 :)
                                                                                                    have q235 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 2 y 33 rfl rfl)
                                                                                                      (Classical.byContradiction q230) q234 (Tropic.Mag.twoMark q12 q68)
                                                                                                    have q236 := Tropic.Mag.plus _ _ _ _ q170 _ (Tropic.Mag.plus _ _ _ _ q215 _ q235)
                                                                                                    have q237 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q151 q66 _ q236 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q239 := fun (q62 : ¬Tropic.Cmp q12 q13 q30 q14) => have q95 := (fun (q92 : Tropic.Good q12 true true q26) =>
                                                                                                      have q93 := (Tropic.Step.sign_zero q12 q26 (@And.left _ _ (@Params.fare_step_trigger q2 p q5)) q92 :);
                                                                                                      have q94 := (Tropic.Step.prod_left q12 q28 q37 q30 (Tropic.Op.divRow q12 q28 q29) (Tropic.Step.prod_left q12 q26 q27 q28 rfl q93) :);
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ q62 q94 :) :); have q97 := (fun (q86 : ¬Tropic.Promo q12 true q26 q36) =>
                                                                                                      have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q52 21 q36 33 rfl rfl) q86 :); have q91 := (Tropic.Lin.plus _ _ _ _
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) q88 (Tropic.Pack.spot (Nat.pow 33 19))
                                                                                                      (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q89 q90) :); (Tropic.Lin.finish q12 q52 true q26 true (Tropic.Pack.spot (Nat.pow 33 20))
                                                                                                      (Tropic.spot_intro q12 q52 20 q26 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 19)) (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.spot (Nat.pow 33 19)))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 0
                                                                                                      (@Tropic.checked q12 q52 _ 33 rfl rfl) q95 :) :); have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97) :);
                                                                                                      have q101 := (fun (q99 : Tropic.Good q12 false false q26) => have q100 := (Tropic.Step.prod_left q12 q28 q37 q30
                                                                                                      (Tropic.Op.divRow q12 q28 q29) (Tropic.Step.prod_left q12 q26 q27 q28 rfl q99) :); (Tropic.Step.cmp_z _ _ _ _ q62 q100 :) :);
                                                                                                      have q107 := (Tropic.Step.prod_nz q12 q36 q37 (q36 / q29) (Tropic.Op.divRow q12 q36 q29)
                                                                                                      (Tropic.Step.cmp_link _ q19 _ _ q98 q101) q106 :); have q108 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 21 q36 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 22 q37 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 q52 23 _ 33 rfl rfl) (Tropic.Op.divRow q12 q36 q29) q107 :); have q109 := (Tropic.Mag.ofUnit _ _ q68 _
                                                                                                      (Tropic.Mag.negUnit _ _ _ q108) :); have q110 := (Tropic.Mag.plus _ _ _ _ q109 _ (@Tropic.Mag.weak q12 q52 q68 q67 _ _
                                                                                                      (@Tropic.spot_intro q12 q52 23 _ 33 rfl rfl) q14 _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) he q107
                                                                                                      (@Tropic.Mag.leftMark q12 q68 q67 q65 (Tropic.Mag.leftMark _ _ _ _ q70))) :); have q113 := (fun
                                                                                                      (q111 : Tropic.Good q12 false false q28) => have q112 := (Tropic.Step.prod_left q12 q28 q37 q30 (Tropic.Op.divRow q12 q28 q29) q111 :);
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ q62 q112 :) :); have q114 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q52 20 q26 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 25 q28 33 rfl rfl) rfl q113 :);
                                                                                                      have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q114) _ (@Tropic.Mag.ofUnit q12 q52 q68 _
                                                                                                      (@Tropic.Mag.ofMul q12 q52 q28 _ (Tropic.spot_intro q12 q52 25 q28 33 rfl rfl) q37 _ (Tropic.spot_intro q12 q52 22 q37 33 rfl rfl) q30 _
                                                                                                      (Tropic.spot_intro q12 q52 13 q30 33 rfl rfl) (Tropic.Op.divRow q12 q28 q29) (@Tropic.Step.cmp_z q12 q13 q30 q14 q62))) :);
                                                                                                      have q143 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q52 20 q26 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 21 q36 33 rfl rfl) q98 q101 (Tropic.Mag.twoMark q12 q68) :); have q144 := (Tropic.Mag.plus _ _ _ _ q115 _
                                                                                                      (Tropic.Mag.plus _ _ _ _ q142 _ q143) :); have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q110) _ q144 :);
                                                                                                      have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 13 q30 33 rfl rfl) q62 q66 _ q145 (@Tropic.checked q12 q52 _ 33 rfl rfl) :);
                                                                                                      have q150 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q146) q149 :);
                                                                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q237) :)
                                                                                                    have q240 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q8) (Classical.byContradiction q239)
                                                                                                    have q241 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q25) (@Iff.refl _) q240
                                                                                                    have q259 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q12 q52 _ (@Tropic.Lin.rzNeg q12 q52 _ q57) _ (@Tropic.Lin.radd q12 q52 _ _
                                                                                                      (@Tropic.spot_intro q12 q52 36 _ 33 rfl rfl) q47 _ (@Tropic.spot_intro q12 q52 37 q47 33 rfl rfl) q31 _
                                                                                                      (Tropic.spot_intro q12 q52 15 q31 33 rfl rfl) (@Tropic.Op.subRow q12 q31 q47)))
                                                                                                    have q260 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q47)
                                                                                                    have q261 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q12 q52 37 q47 33 rfl rfl) q260
                                                                                                    have q262 := Tropic.Lin.plus _ _ _ _ _ q259 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37))) q261
                                                                                                    have q263 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q12 q52 14 q32 33 rfl rfl) (Tropic.Op.maxX q12 q5 q47)
                                                                                                    have q267 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q52 _ q153 _ (@Tropic.Lin.radd q12 q52 q5 _
                                                                                                      (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) q48 _ (@Tropic.spot_intro q12 q52 38 q48 33 rfl rfl) y _
                                                                                                      (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) (@Tropic.Op.subRow q12 y q48))) _ q154
                                                                                                    have q268 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) (Classical.byContradiction q195)
                                                                                                    have q269 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 35))) q224 (Tropic.Pack.spot (Nat.pow 33 31)) q268
                                                                                                    have q270 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q267) _ q269
                                                                                                    have q272 := Tropic.spot_intro q12 q52 39 (Slot.t s) 33 rfl rfl
                                                                                                    have q275 := fun (q273 : Tropic.Good q12 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s))
                                                                                                      (Tropic.Op.ltNot q12 q47 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q12 (Slot.t s) true q273)
                                                                                                    have q276 := Tropic.Step.prod_nz q12 (Slot.t s) q41 q48 rfl q275 q141
                                                                                                    have q277 := Tropic.Mag.ofMul _ _ _ _ q272 _ _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 38 q48 33 rfl rfl) rfl q276
                                                                                                    have q278 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q174 _ q277) _ q180
                                                                                                    have q279 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q174)
                                                                                                    have q280 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q19 _ _ q138 q141) q279
                                                                                                    have q281 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q52 q174 q19 q38 _ (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl) (@Tropic.Step.cost_lb q12 q38) (@Tropic.Step.cmp_z q12 q63 q38 q14 q147)
                                                                                                      (Tropic.Mag.twoMark q12 q174)) _ q280
                                                                                                    have q285 := @Iff.mp _ (Tropic.Good q12 true true q49) (Tropic.Op.leSub q12 (Slot.t s) q38) (@And.right _ _ (@And.right _ _ hs))
                                                                                                    have q286 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q12 q52 40 q49 33 rfl rfl) q285
                                                                                                    have q290 := fun (q283 : ¬Tropic.Promo q12 true (Slot.t s) q38) => have q284 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) q283 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 26))) q284 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 40))) q286 :); have q288 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                      (@Tropic.Lin.ofZero q12 q52 _ _ _ (@Tropic.Lin.radd q12 q52 q49 _ (@Tropic.spot_intro q12 q52 40 q49 33 rfl rfl) q38 _
                                                                                                      (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) _ _ q272 (@Tropic.Op.subRow q12 _ q38))) _ q287 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 39)) q272 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 40)) (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 39)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 40))))) q288 0 (@Tropic.checked q12 q52 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q47 (Slot.t s)) (Slot.t_pos s)) :)
                                                                                                    have q291 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q290)
                                                                                                    have q292 := Tropic.Mag.weak _ _ _ q19 _ _ q272 _ _ (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) q291 q275 (Tropic.Mag.twoMark q12 q174)
                                                                                                    have q297 := fun (q271 : Tropic.Cmp q12 q19 q40 q48) => have q282 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 38 q48 33 rfl rfl) q271 q234
                                                                                                      (Tropic.Mag.twoMark q12 q174) :); have q293 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q52 q174 _
                                                                                                      (@Tropic.Mag.weak q12 q52 q174 q19 q41 _ (Tropic.spot_intro q12 q52 31 q41 33 rfl rfl) q27 _
                                                                                                      (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) q138 q141 (Tropic.Mag.twoMark q12 q174)) _ (@Tropic.Mag.weak q12 q52 q174 q19 q39 _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q40 _ (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) (Classical.byContradiction q214)
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.twoMark q12 q174))) _ (Tropic.Mag.plus _ _ _ _ q282 _ q292) :);
                                                                                                      have q294 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q278 _ q281) _ q293 :); have q295 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q151 q66 _ q294
                                                                                                      (@Tropic.checked q12 q52 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q295 q183) :)
                                                                                                    have q298 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q52 38 q48 33 rfl rfl) q297
                                                                                                    have q300 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q12 q52 30 q42 33 rfl rfl) (Classical.byContradiction q129)
                                                                                                    have q304 := fun (q266 : ¬Tropic.Promo q12 true q40 q5) => have q299 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) q266 :); have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 1))) q299 (Tropic.Pack.spot (Nat.pow 33 30)) q300 :); have q302 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 38))) q298 _ q301 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q40 true (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 35)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29))
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 0))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 35))) (Tropic.Pack.spot (Nat.pow 33 31))))
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 33 1))) (Tropic.Pack.spot (Nat.pow 33 30))))) (Tropic.Lin.plus _ _ _ _ _ q270 _ q302) 0
                                                                                                         (@Tropic.checked q12 q52 _ 33 rfl rfl) q228 :)
                                                                                                    have q305 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q304)
                                                                                                    have q307 := fun (q258 : ¬Tropic.Cmp q12 q19 q5 (Tropic.Op.sub q12 q31 q47)) => have q264 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                      (@Tropic.spot_intro q12 q52 36 _ 33 rfl rfl) q258 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 14)) q263
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))) q264 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q5 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14))
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 36)) (Tropic.Pack.spot (Nat.pow 33 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 36))))) (Tropic.Lin.plus _ _ _ _ _ q262 _ q265) 0 (@Tropic.checked q12 q52 _ 33 rfl rfl) q305 :)
                                                                                                    have q308 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q304)
                                                                                                    have q310 := fun (q257 : ¬Tropic.Good q12 false false q32) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q307)
                                                                                                      (Tropic.Step.cmp_link _ q19 _ _ q308 q234) (Tropic.Op.maxComp q12 q5 q47 q257)
                                                                                                    have q311 := Tropic.Lin.ofGood _ _ false q21 true _ _ (Tropic.spot_intro q12 q52 14 q32 33 rfl rfl) (Classical.byContradiction q310)
                                                                                                    have q314 := @Iff.mp _ (¬Tropic.Cmp q12 q103 q50 q14) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                                                                    have q316 := fun (q313 : Tropic.Good q12 false false q51) => have q315 := (@Iff.mp (Tropic.Good q12 false false q51)
                                                                                                      (Tropic.Good q12 false false q50) (Tropic.Step.pow_zero_link q12 q50 q51 3 rfl) q313 :); (Tropic.Step.cmp_z _ _ _ _ q314 q315 :)
                                                                                                    have q320 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl)
                                                                                                      (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.rootMark q12 q19)
                                                                                                    have q322 := @Iff.mp _ (¬Tropic.Cmp q12 q19 q13 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                                                    have q323 := Tropic.checked q12 q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 6))))))) 33 rfl rfl
                                                                                                    have q325 := fun (q317 : Tropic.Cmp q12 q19 q24 q14) => have q318 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) _ (@Tropic.Mag.plus q12 q52 q19 _ (@Tropic.Mag.ofUnit q12 q52 q19 _
                                                                                                      (Tropic.Mag.negUnit _ _ _ q76)) _ (@Tropic.Mag.weak q12 q52 q19 q19 q24 _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) q14 _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q317 (@Tropic.Step.cmp_link q12 q19 q13 q24 (Tropic.Step.cost_lb q12 q13)
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ q80)) (@Tropic.Mag.rootMark q12 q19))) (@Tropic.checked q12 q52 _ 33 rfl rfl) :);
                                                                                                      have q319 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) q318 :); have q321 := (Tropic.Mag.plus _ _ _ _
                                                                                                      (Tropic.Mag.ofUnit _ _ q19 _ q76) _ (Tropic.Mag.plus _ _ _ _ q319 _ q320) :); have q324 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) q322 q66 _ q321 q323 :);
                                                                                                      (Tropic.Mag.finish _ _ q324 :)
                                                                                                    have q326 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                                                                    let q327 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12
                                                                                                      (Tropic.Mag.join q12 q103 q63) q38) q67) q65) q23
                                                                                                    have q328 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl)
                                                                                                      (Tropic.Step.cost_ub _ _ q325) q326 (Tropic.Mag.twoMark q12 q327)
                                                                                                    have q329 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q327 _ q65 (@Tropic.Mag.leftMark q12 q327 _ q23
                                                                                                      (@Tropic.Mag.rootMark q12 q327)))
                                                                                                    have q330 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q329)
                                                                                                    have q331 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q80) q330
                                                                                                    have q332 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q52 _ _ (Tropic.Mag.negUnit _ _ _ q76)) _ (Tropic.Mag.plus _ _ _ _ q328 _ q331)
                                                                                                    have q333 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) _ q332 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q336 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q52 42 q29 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 22 q37 33 rfl rfl) rfl
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ q104)
                                                                                                    have q337 := Tropic.Mag.ofUnit _ _ q327 _ (Tropic.Mag.negUnit _ _ _ q336)
                                                                                                    have q338 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q329)
                                                                                                    have q339 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q19 _ _ q138 q141) q338
                                                                                                    have q341 := Tropic.Step.prod_nz q12 q27 q37 q33 (Tropic.Op.divRow q12 q27 q29) (Tropic.Step.cmp_link _ q19 _ _ q138 q141) q106
                                                                                                    have q342 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q52 24 q27 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 22 q37 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) (Tropic.Op.divRow q12 q27 q29) q341
                                                                                                    have q343 := Tropic.Mag.ofUnit _ _ q327 _ (@Tropic.Mag.negUnit q12 q52 _ (@Tropic.Mag.ofPow q12 q52 q50 _
                                                                                                      (@Tropic.spot_intro q12 q52 43 q50 33 rfl rfl) q51 _ (Tropic.spot_intro q12 q52 41 q51 33 rfl rfl) 4 rfl
                                                                                                      (@Tropic.Step.cmp_z q12 q103 q50 q14 q314)))
                                                                                                    have q344 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q327 _ q342) _ q343
                                                                                                    have q349 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q327 _ q76) _ (@Tropic.Mag.plus q12 q52 q327 _
                                                                                                      (@Tropic.Mag.marked q12 q52 q327 q38 _ (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl) (@Tropic.Mag.rightMark q12 q327 _ q38 q329)) _
                                                                                                      (@Tropic.Mag.weak q12 q52 q327 q19 q38 _ (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q52 27 _ 33 rfl rfl)
                                                                                                      (@Tropic.Step.cost_lb q12 q38) (@Tropic.Step.cmp_z q12 q63 q38 q14 q147) (Tropic.Mag.twoMark q12 q327)))
                                                                                                    have q350 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 26 q38 33 rfl rfl) q147 q66 _ q349 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q351 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q327 _ q65 (@Tropic.Mag.leftMark q12 q327 _ q23
                                                                                                      (@Tropic.Mag.rootMark q12 q327)))
                                                                                                    have q352 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@And.left _ _ hy)) q168 q351
                                                                                                    have q353 := Tropic.Mag.plus _ _ _ _ q352 _ (@Tropic.Mag.plus q12 q52 q327 _ (@Tropic.Mag.weak q12 q52 q327 q19 q39 _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q40 _ (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) (Classical.byContradiction q214)
                                                                                                      (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.twoMark q12 q327)) _ (@Tropic.Mag.weak q12 q52 q327 q19 q40 _
                                                                                                      (Tropic.spot_intro q12 q52 29 q40 33 rfl rfl) y _ (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) (Classical.byContradiction q230) q234
                                                                                                      (Tropic.Mag.twoMark q12 q327)))
                                                                                                    have q354 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 28 q39 33 rfl rfl) q151 q66 _ q353 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q356 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 3 q22 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q64) (@Tropic.Mag.rightMark q12 q327 _ q65
                                                                                                      (@Tropic.Mag.leftMark q12 q327 _ q23 (@Tropic.Mag.rootMark q12 q327)))
                                                                                                    have q357 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 3 q22 33 rfl rfl)
                                                                                                      (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q66 _ q356 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q358 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q52 5 _ 33 rfl rfl) (@Tropic.Mag.rightMark q12 q327 _ q23
                                                                                                      (@Tropic.Mag.rootMark q12 q327))
                                                                                                    have q359 := Tropic.Mag.plus _ _ _ _ q358 _ (@Tropic.Mag.weak q12 q52 q327 q19 q23 _ (Tropic.spot_intro q12 q52 4 q23 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 q52 5 _ 33 rfl rfl) (@Tropic.Step.cost_lb q12 q23) (@Tropic.Step.cmp_z q12 q65 q23 q14 q75)
                                                                                                      (Tropic.Mag.twoMark q12 q327))
                                                                                                    have q360 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q327 _ q76) _ q359
                                                                                                    have q361 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 4 q23 33 rfl rfl) q75 q66 _ q360 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q363 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) q80 q66 _ (@Tropic.Mag.plus q12 q52 q327 _ (Tropic.Mag.ofUnit _ _ q327 _ q76) _
                                                                                                      (@Tropic.Mag.plus q12 q52 q327 _ (@Tropic.Mag.marked q12 q52 q327 q13 _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) q333) _
                                                                                                      (@Tropic.Mag.weak q12 q52 q327 q19 q13 _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) q24 _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl)
                                                                                                      (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q12 q327)))) q323
                                                                                                    have q368 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q52 _ (@Tropic.Lin.radd q12 q52 _ _
                                                                                                      (@Tropic.spot_intro q12 q52 44 _ 33 rfl rfl) q30 _ (Tropic.spot_intro q12 q52 13 q30 33 rfl rfl) q5 _
                                                                                                      (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) (@Tropic.Op.subRow q12 q5 q30)) _ q57) _ (@Tropic.Lin.rzPlus q12 q52 _
                                                                                                      (@Tropic.Lin.radd q12 q52 q31 _ (Tropic.spot_intro q12 q52 15 q31 33 rfl rfl) q33 _ (Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) q34 _
                                                                                                      (@Tropic.spot_intro q12 q52 17 q34 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q52 q35 _ (Tropic.spot_intro q12 q52 18 q35 33 rfl rfl) q34 _
                                                                                                      (@Tropic.spot_intro q12 q52 17 q34 33 rfl rfl) q30 _ (Tropic.spot_intro q12 q52 13 q30 33 rfl rfl) (@Tropic.Op.subRow q12 q30 q34)))
                                                                                                    have q369 := @Iff.mp (q5 ≤ q8) (Tropic.Good q12 true true (Tropic.Op.sub q12 q5 q30)) (Tropic.Op.leSub q12 q5 q30) (@And.left _ _
                                                                                                      (@And.right _ _ (@Params.fare_step_trigger q2 p q5)))
                                                                                                    have q370 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (@Tropic.spot_intro q12 q52 44 _ 33 rfl rfl) q369
                                                                                                    have q371 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q35 _ q368) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 44))) q370
                                                                                                    have q372 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q310)
                                                                                                    have q373 := Tropic.Lin.ofGood q12 q52 true q35 true q32 (Tropic.Pack.spot (Nat.pow 33 14))
                                                                                                      (Tropic.spot_intro q12 q52 14 q32 33 rfl rfl) q372
                                                                                                    have q385 := @Iff.mp (q8 ≤ q34) (Tropic.Good q12 true true q35) (Tropic.Op.leSub q12 q30 q34) (@And.right _ _ (@And.right _ _
                                                                                                      (@Params.fare_step_trigger q2 p q5)))
                                                                                                    let q401 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q13 q67) q65) q23
                                                                                                    have q402 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q401)
                                                                                                    have q403 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q402)
                                                                                                    have q404 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@And.left _ _ hy)) q168 q403
                                                                                                    have q406 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q12 q52 _ (@Tropic.Lin.radd q12 q52 q5 _
                                                                                                      (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) q48 _ (Tropic.spot_intro q12 q52 38 q48 33 rfl rfl) y _
                                                                                                      (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) (@Tropic.Op.subRow q12 y q48)))
                                                                                                    have q410 := fun (q408 : ¬Tropic.Good q12 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s))
                                                                                                      (Tropic.Op.ltNot q12 q47 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q408)
                                                                                                    have q411 := Tropic.Step.prod_sign q12 (Slot.t s) q41 q48 rfl false false (Classical.byContradiction q410) (Classical.byContradiction q195)
                                                                                                    have q412 := Tropic.Lin.ofGood _ _ _ q5 false _ _ (Tropic.spot_intro q12 q52 38 q48 33 rfl rfl) q411
                                                                                                    have q415 := fun (q405 : ¬Tropic.Cmp q12 q19 q5 y) => have q407 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) q405 :); have q413 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 2))) q407 (Tropic.Pack.spot (Nat.pow 33 38)) q412 :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q5 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 38)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))
                                                                                                         (Tropic.Pack.spot (Nat.pow 33 38)))) (Tropic.Lin.plus _ _ _ _ _ q406 _ q413) 0 (@Tropic.checked q12 q52 _ 33 rfl rfl) q305 :)
                                                                                                    have q416 := Tropic.Mag.weak q12 q52 q401 q19 q5 (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q12 q52 1 q5 33 rfl rfl) y
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q12 q52 2 y 33 rfl rfl) (Classical.byContradiction q415)
                                                                                                      (Tropic.Step.cmp_link _ q19 _ _ q308 q234) (Tropic.Mag.twoMark q12 q401)
                                                                                                    have q418 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 3 q22 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl)
                                                                                                      (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q64) (@Tropic.Mag.rightMark q12 q401 _ q65 q402)
                                                                                                    have q419 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 3 q22 33 rfl rfl)
                                                                                                      (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q66 _ q418 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q420 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q401 _ q76) _ (@Tropic.Mag.plus q12 q52 q401 _
                                                                                                      (@Tropic.Mag.marked q12 q52 q401 q23 _ (@Tropic.spot_intro q12 q52 5 _ 33 rfl rfl) (@Tropic.Mag.rightMark q12 q401 _ q23
                                                                                                      (Tropic.Mag.rootMark q12 q401))) _ (@Tropic.Mag.weak q12 q52 q401 q19 q23 _ (Tropic.spot_intro q12 q52 4 q23 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 q52 5 _ 33 rfl rfl) (@Tropic.Step.cost_lb q12 q23) (@Tropic.Step.cmp_z q12 q65 q23 q14 q75)
                                                                                                      (Tropic.Mag.twoMark q12 q401)))
                                                                                                    have q421 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 4 q23 33 rfl rfl) q75 q66 _ q420 (@Tropic.checked q12 q52 _ 33 rfl rfl)
                                                                                                    have q423 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q401 _ q76) _ (@Tropic.Mag.plus q12 q52 q401 _
                                                                                                      (@Tropic.Mag.marked q12 q52 q401 q13 _ (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) (@Tropic.Mag.leftMark q12 q401 q13 q67
                                                                                                      (Tropic.Mag.leftMark _ _ _ _ q402))) _ (@Tropic.Mag.weak q12 q52 q401 q19 q13 _ (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) q24 _
                                                                                                      (Tropic.spot_intro q12 q52 7 q24 33 rfl rfl) (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q12 q401)))
                                                                                                    have q424 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 6 q13 33 rfl rfl) q80 q66 _ q423 q323
                                                                                                    have q426 := fun (q1 : ¬q6 = q9) => have q244 := (fun (q242 : Tropic.Good q12 false false q21) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q6 q9)
                                                                                                      (@Iff.mpr _ _ (@Tropic.Op.eqSub q12 q16 q20) q242)) :); have q247 := (fun (q246 : q16 = q20) => q1 (@Iff.mpr _ _
                                                                                                      (@RTrop.eq q4 q6 q9) q246) :); have q248 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q6 q9) (Iff.mpr (@Iff.refl _) q247) :);
                                                                                                      have q250 := (fun (q245 : ¬Tropic.Cmp q12 q13 q14 q21) => @Iff.mp _ (¬¬Grow q13 1 (q16 - q20)) (@Iff.refl _) q248 (@Iff.mpr _ _
                                                                                                      (@Iff.refl _) q245) :); have q251 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 9 q21 33 rfl rfl) (Classical.byContradiction q250) q66 (Tropic.Mag.rootMark q12 q13) :); have q254 := (fun
                                                                                                      (q61 : Tropic.Cmp q12 q19 q21 q25) => have q252 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q52 9 q21 33 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q12 q52 12 q25 33 rfl rfl) q61 q244 (Tropic.Mag.twoMark q12 q13) :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 12 q25 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q241
                                                                                                      (Tropic.Step.cmp_link _ _ _ _ q61 q244) _ (Tropic.Mag.plus _ _ _ _ q251 _ q252) (@Tropic.checked q12 q52 _ 33 rfl rfl) :);
                                                                                                      (Tropic.Mag.finish _ _ q253 :) :); have q255 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                      (Tropic.spot_intro q12 q52 12 q25 33 rfl rfl) q254 :); have q334 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 9 q21 33 rfl rfl)
                                                                                                      (Classical.byContradiction q250) q66 q333 :); have q335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q52 _ _
                                                                                                      (@Tropic.Mag.ofUnit q12 q52 _ _ q76) 4) _ q334 :); have q340 := (Tropic.Mag.plus _ _ _ _ q335 _ (Tropic.Mag.plus _ _ _ _ q337 _ q339) :);
                                                                                                      have q365 := (fun (q312 : Tropic.Cmp q12 q19 q21 q33) => have q345 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 9 q21 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) q312 q244 (Tropic.Mag.twoMark q12 q327) :);
                                                                                                      have q346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q52 q327 _ (@Tropic.Mag.strong q12 q52 q327 q103 q14 _
                                                                                                      (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q50 _ (@Tropic.spot_intro q12 q52 43 q50 33 rfl rfl) q314 q66) 4) _ q345 :);
                                                                                                      have q347 := (Tropic.Mag.plus _ _ _ _ q340 _ (Tropic.Mag.plus _ _ _ _ q344 _ q346) :); have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 41 q51 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 42 q29 33 rfl rfl) q104 q316 _ q347
                                                                                                      (@Tropic.checked q12 q52 _ 33 rfl rfl) :); have q355 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q348 q350) q354 :);
                                                                                                      have q362 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q355 q357) q361 :); (Tropic.Mag.finish _ _
                                                                                                      (Tropic.Mag.joinOut _ _ _ _ q362 q363) :) :); have q366 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) q365 :); have q389 := (fun (q367 : Tropic.Cmp q12 q19 q21 q35) => have q381 := (fun
                                                                                                      (q374 : Tropic.Cmp q12 q19 q35 q33) => have q375 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q52 q327 _
                                                                                                      (@Tropic.Mag.strong q12 q52 q327 q103 q14 _ (Tropic.spot_intro q12 q52 0 q14 33 rfl rfl) q50 _
                                                                                                      (@Tropic.spot_intro q12 q52 43 q50 33 rfl rfl) q314 q66) 4) _ (@Tropic.Mag.plus q12 q52 q327 _ (@Tropic.Mag.weak q12 q52 q327 q19 q21 _
                                                                                                      (Tropic.spot_intro q12 q52 9 q21 33 rfl rfl) q35 _ (Tropic.spot_intro q12 q52 18 q35 33 rfl rfl) q367 q244
                                                                                                      (Tropic.Mag.twoMark q12 q327)) _ (@Tropic.Mag.weak q12 q52 q327 q19 q35 _ (Tropic.spot_intro q12 q52 18 q35 33 rfl rfl) q33 _
                                                                                                      (Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) q374 (@Tropic.Step.cmp_link q12 q19 q21 q35 q367 q244) (Tropic.Mag.twoMark q12 q327))) :);
                                                                                                      have q376 := (Tropic.Mag.plus _ _ _ _ q340 _ (Tropic.Mag.plus _ _ _ _ q344 _ q375) :); have q377 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (Tropic.spot_intro q12 q52 41 q51 33 rfl rfl) _ _ (Tropic.spot_intro q12 q52 42 q29 33 rfl rfl) q104 q316 _ q376
                                                                                                      (@Tropic.checked q12 q52 _ 33 rfl rfl) :); have q378 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q377 q350) q354 :);
                                                                                                      have q379 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q378 q357) q361 :); (Tropic.Mag.finish _ _
                                                                                                      (Tropic.Mag.joinOut _ _ _ _ q379 q363) :) :); have q382 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 16 q33 33 rfl rfl) q381 :); have q383 := (Tropic.Lin.plus q12 q52 true q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 14))) q373 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q382 :); have q387 := (fun
                                                                                                      (q384 : Tropic.Good q12 true false q35) => Tropic.Step.cmp_link _ _ _ _ q367 q244 (Tropic.Step.sign_zero _ _ q384 q385) :);
                                                                                                      (Tropic.Lin.finish q12 q52 true q35 false (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.spot_intro q12 q52 18 q35 33 rfl rfl)
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 44)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 44)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q371 _ q383) 0 (@Tropic.checked q12 q52 _ 33 rfl rfl) q387 :) :);
                                                                                                      have q390 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q52 18 q35 33 rfl rfl) q389 :);
                                                                                                      have q391 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q366 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 18))) q390 :); have q392 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q311 _ q391 :);
                                                                                                      have q395 := (fun (q18 : ¬Tropic.Cmp q12 q19 q21 q17) => have q60 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                      (Tropic.spot_intro q12 q52 8 q17 33 rfl rfl) q18 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 8))) q60 (Tropic.Pack.spot (Nat.pow 33 12)) q255 :); have q393 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q59 _ q256) _ q392 :); (Tropic.Lin.finish q12 q52 false q21 false (Tropic.Pack.spot (Nat.pow 33 9))
                                                                                                      (@Tropic.spot_intro q12 _ 9 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))))
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.spot (Nat.pow 33 12))))
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18)))))) q393 0 (@Tropic.checked q12 q52 _ 33 rfl rfl) q244 :) :);
                                                                                                      have q396 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q395) q244 :); have q398 := (fun
                                                                                                      (q15 : ¬Tropic.Cmp q12 q13 q14 q17) => have q397 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 8 q17 33 rfl rfl) _ _
                                                                                                      (@Tropic.spot_intro q12 _ 0 q14 33 rfl rfl) q15 q396 _ (@Tropic.Mag.plus q12 q52 q13 _ q251 _ (@Tropic.Mag.weak q12 q52 q13 q19 q21 _
                                                                                                      (Tropic.spot_intro q12 q52 9 q21 33 rfl rfl) q17 _ (Tropic.spot_intro q12 q52 8 q17 33 rfl rfl) (Classical.byContradiction q395) q244
                                                                                                      (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q52 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q397 :) :); have q400 := (fun
                                                                                                      (q10 : Tropic.Cmp q12 q13 q5 q14) => @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                                                      (@Scale.res_approx q4 q5) q10) (Classical.byContradiction q398) :); have q417 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                      (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q5 33 rfl rfl) q400 q66 _ (Tropic.Mag.plus _ _ _ _ q404 _ q416)
                                                                                                      (@Tropic.checked q12 q52 _ 33 rfl rfl) :); have q422 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q417 q419) q421 :);
                                                                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q422 q424) :)
                                                                                                    exact Classical.byContradiction q426),
    ← Scale.res_mul (by unfold e; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   let q4 := q3.G
                                   let q5 : (Hy ℤ) := hnatCast (Params.step q2 p (y - Slot.mu s))
                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                   let q8 := Scale.v q3.u
                                   let q9 := q3.bar
                                   let q10 := Tropic.Step.one q7
                                   have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q12 := Scale.v q3.r
                                   have q13 := Tropic.Step.cmp_link q7 q12 q9 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                   let q14 : (Hy ℝ) := hintCast q5
                                   let q15 := q14 * HPrime.log p
                                   let q16 : (Hy ℝ) := hnatCast q3.n
                                   let q17 := q15 / q16
                                   let q18 := Tropic.Op.inv q7 q16
                                   let q19 : (Hy ℝ) := hintCast (hnatCast e)
                                   let q20 := q19 / q16
                                   let q21 := Scale.v q3.h
                                   let q22 := Scale.v q4
                                   let q23 := Scale.v (Params.d q2)
                                   let q24 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q17) (Tropic.fork q7 2 (fun h => q14) fun h =>
                                                                      HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q15) fun h => q18) (Tropic.fork q7 6 (fun h => q19) fun h => q20))) (Tropic.fork q7 11 (Tropic.fork q7 9
                                     (Tropic.fork q7 8 (fun h => q9) fun h => q21) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q22)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q22) fun h => q23)
                                     (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 q23) fun h => Tropic.Op.sub q7 q19 q14))) }
                                   have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl)
                                   let q26 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q22 q23) q12) q21) q8
                                   have q27 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q25)
                                   have q28 := Tropic.spot_intro q7 q24 3 (HPrime.log p) 19 rfl rfl
                                   have q35 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 15 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q24 2 q14 19 rfl rfl) q19 _
                                     (Tropic.spot_intro q7 q24 6 q19 19 rfl rfl) (@Tropic.Op.subRow q7 q19 q14)))
                                   have q37 := Tropic.spot_intro q7 q24 15 (Tropic.Op.sub q7 q19 q14) 19 rfl rfl
                                   have q38 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q19 q14) rfl)
                                   let q52 := Tropic.Step.two q7
                                   have q54 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q16 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                   have q56 := fun (q53 : Tropic.Good q7 false false q18) => have q55 := (Iff.mp (Tropic.Step.inv_good q7 q16 q18 rfl false false) q53 :); (Tropic.Step.cmp_z _ _ _ _ q54 q55 :)
                                   have q60 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q26 _ q21 (@Tropic.Mag.leftMark q7 q26 _ q8 (@Tropic.Mag.rootMark q7 q26)))
                                   have q70 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))))) 19 rfl rfl
                                   have q72 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q26 _ q21 (@Tropic.Mag.leftMark q7 q26 _ q8 (@Tropic.Mag.rootMark q7 q26)))
                                   have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11) q72
                                   have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                     (@Params.gaps_d q2))) q13 _ q73 (@Tropic.checked q7 q24 _ 19 rfl rfl)
                                   have q75 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q76 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q21 q10) (@Iff.refl _) (And.left (And.right q75))
                                   have q77 := Tropic.spot_intro q7 q24 10 (Tropic.Step.cost q7 q21) 19 rfl rfl
                                   have q78 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q26 _ q8 (@Tropic.Mag.rootMark q7 q26))
                                   have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q77 q78) _ (@Tropic.Mag.weak q7 q24 q26 q52 q21 _ (Tropic.spot_intro q7 q24 9 q21 19 rfl rfl) _ _ q77 (@Tropic.Step.cost_lb q7 q21)
                                     (@Tropic.Step.cmp_z q7 q12 q21 q10 q76) (Tropic.Mag.twoMark q7 q26))
                                   have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q25) _ q79
                                   have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q21 19 rfl rfl) q76 q13 _ q80 (@Tropic.checked q7 q24 _ 19 rfl rfl)
                                   have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 12 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q60)
                                   have q84 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q22 q10) (@Iff.refl _) (@And.right _ _ (And.right q75))
                                   have q85 := Tropic.spot_intro q7 q24 12 (Tropic.Step.cost q7 q22) 19 rfl rfl
                                   have q86 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q24 11 q22 19 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q7 q26)
                                   have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q25) _ (Tropic.Mag.plus _ _ _ _ q83 _ q86)
                                   have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 q22 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                     (And.right q75))) q13 _ q87 (@Tropic.checked q7 q24 _ 19 rfl rfl)
                                   have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 14 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q60)
                                   have q90 := @Iff.mp _ (¬Tropic.Cmp q7 (Params.floorWide q2) q23 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q91 := Tropic.spot_intro q7 q24 14 (Tropic.Step.cost q7 q23) 19 rfl rfl
                                   have q92 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q24 13 q23 19 rfl rfl) _ _ q91 (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q7 q26)
                                   have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q25) _ (Tropic.Mag.plus _ _ _ _ q89 _ q92)
                                   have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 13 q23 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                     (@Params.gaps_d q2))) q13 _ q93 (@Tropic.checked q7 q24 _ 19 rfl rfl)
                                   have q96 := fun (q1 : ¬Scale.Mod q4 (Params.fare q2 p q5)) => have q31 := (fun (q29 : Tropic.Good q7 false false q15) => have q30 := (Tropic.Step.prod_left q7 q15 q18 q17
                                     (Tropic.Op.divRow q7 q15 q16) q29 :); (Tropic.Step.cmp_z q7 q22 q17 q10 q1 q30 :) :); have q32 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 2 q14 19 rfl rfl) _ _ q28 _ _
                                     (Tropic.spot_intro q7 q24 4 q15 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) q31 :); have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q32) _ (@Tropic.Mag.ofUnit q7 q24 q26 _
                                     (@Tropic.Mag.ofMul q7 q24 q15 _ (Tropic.spot_intro q7 q24 4 q15 19 rfl rfl) q18 _ (@Tropic.spot_intro q7 q24 5 q18 19 rfl rfl) q17 _ (@Tropic.spot_intro q7 q24 1 q17 19 rfl rfl)
                                     (Tropic.Op.divRow q7 q15 q16) (@Tropic.Step.cmp_z q7 q22 q17 q10 q1))) :); have q44 := (fun (q40 : Tropic.Good q7 true true q14) => have q41 := (Tropic.Step.sign_zero q7 q14 (@And.left _ _
                                     (@Params.fare_step_trigger q2 p _)) q40 :); have q42 := (Tropic.Step.prod_left q7 q14 (HPrime.log p) q15 rfl q41 :); have q43 := (Tropic.Step.prod_left q7 q15 q18 q17
                                     (Tropic.Op.divRow q7 q15 q16) q42 :); (Tropic.Step.cmp_z q7 q22 q17 q10 q1 q43 :) :); have q46 := (fun (q34 : ¬Tropic.Promo q7 true q14 q19) => have q36 := (Tropic.Lin.ofNotPromo q7 q24 q14 true q19
                                     (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q7 q24 6 q19 19 rfl rfl) q34 :); have q39 := (Tropic.Lin.plus q7 q24 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q36
                                     (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q37 q38) :); (Tropic.Lin.finish q7 q24 true q14 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q7 q24 2 q14 19 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.spot (Nat.pow 19 15)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q7 q24 _ 19 rfl rfl) q44 :) :);
                                     have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46) :); have q51 := (fun (q48 : Tropic.Good q7 false false q14) => have q49 := (Tropic.Step.prod_left q7 q14
                                     (HPrime.log p) q15 rfl q48 :); have q50 := (Tropic.Step.prod_left q7 q15 q18 q17 (Tropic.Op.divRow q7 q15 q16) q49 :); (Tropic.Step.cmp_z q7 q22 q17 q10 q1 q50 :) :);
                                     have q57 := (Tropic.Step.prod_nz q7 q19 q18 q20 (Tropic.Op.divRow q7 q19 q16) (Tropic.Step.cmp_link _ q52 _ _ q47 q51) q56 :); have q58 := (Tropic.Mag.ofMul q7 q24 q19 (Tropic.Pack.spot (Nat.pow 19 6))
                                     (Tropic.spot_intro q7 q24 6 q19 19 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q24 5 q18 19 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 19 7))
                                     (Tropic.spot_intro q7 q24 7 q20 19 rfl rfl) (Tropic.Op.divRow q7 q19 q16) q57 :); have q59 := (Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q58) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (Tropic.spot_intro q7 q24 7 q20 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) he q57 (Tropic.Mag.rightMark _ _ _ _ q60) :); have q65 := (fun (q62 : Tropic.Good q7 false false
                                     (HPrime.log p)) => have q63 := (Tropic.Step.prod_right q7 q14 (HPrime.log p) q15 rfl q62 :); have q64 := (Tropic.Step.prod_left q7 q15 q18 q17 (Tropic.Op.divRow q7 q15 q16) q63 :);
                                     (Tropic.Step.cmp_z q7 q22 q17 q10 q1 q64 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q65
                                     (@Tropic.Mag.rightMark q7 q26 _ q8 (@Tropic.Mag.rootMark q7 q26)) :); have q67 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q7 q24 2 q14 19 rfl rfl) _ _
                                     (Tropic.spot_intro q7 q24 6 q19 19 rfl rfl) q47 q51 (Tropic.Mag.twoMark q7 q26) :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q61) _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) :);
                                     have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q27 _ q33) _ q68 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q10 19 rfl rfl) _ _
                                     (Tropic.spot_intro q7 q24 1 q17 19 rfl rfl) q1 q13 _ q69 q70 :); have q82 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q74) q81 :); have q95 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q82 q88) q94 :); (Tropic.Mag.finish _ _ q95 :)
                                   exact Classical.byContradiction q96)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 := z.toParams
                                                                              let q3 := q2.toSettings
                                                                              let q4 := q3.G
                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                              let q7 := Scale.v q3.u
                                                                              let q8 := q3.bar
                                                                              let q9 := Tropic.Step.one q6
                                                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                              let q11 := Scale.v q3.r
                                                                              have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                              let q14 := Tropic.Step.two q6
                                                                              let q15 := HB.ell (Slot.I s)
                                                                              let q16 := Slot.t s * Slot.ell s
                                                                              let q17 := (Slot.a s)⁻¹
                                                                              let q18 := Slot.mu s / Slot.a s
                                                                              let q19 := Params.slotCap q2
                                                                              let q20 := Tropic.Op.sub q6 (Slot.nu s) q18
                                                                              let q21 := Scale.v q3.h
                                                                              let q22 := Params.floorWide q2
                                                                              let q23 := Scale.v (Params.d q2)
                                                                              let q24 := Tropic.Op.sub q6 q22 y
                                                                              let q25 := Tropic.Op.sub q6 q22 q9
                                                                              let q26 := Tropic.Op.sub q6 q17 q19
                                                                              let q27 := Tropic.Op.sub q6 (Slot.t s) q19
                                                                              let q28 := Slot.mu s / Slot.b s
                                                                              let q29 := Tropic.Op.sub q6 q28 (Slot.nu s)
                                                                              let q30 := HB.b (Slot.I s)
                                                                              let q31 := HB.a (Slot.I s)
                                                                              let q32 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1
                                                                                                                 (fun h => Slot.nu s) fun h => y)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Slot.t s) fun h => q15) (Tropic.fork q6 5
                                                                                                                 (fun h => q16) fun h => q17))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => q18) fun h =>
                                                                                                                 Tropic.Step.cost q6 q19) (Tropic.fork q6 9 (fun h => q19) fun h => q20)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q8)
                                                                                                                 fun h => q21) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q21) fun h => Scale.v q4)))) (Tropic.fork q6 21
                                                                                (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 16 (fun h => q22) fun h => Tropic.Step.cost q6 q22))
                                                                                (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => q23) fun h => Tropic.Step.cost q6 q23) (Tropic.fork q6 20 (fun h => q24) fun h => q25))) (Tropic.fork q6 25
                                                                                (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => Tropic.Op.sub q6 q9 q15) fun h => q26) (Tropic.fork q6 24 (fun h => q27) fun h => q29)) (Tropic.fork q6 27
                                                                                (Tropic.fork q6 26 (fun h => q28) fun h => Tropic.Op.sub q6 q30 q31) (Tropic.fork q6 28 (fun h => q31) fun h => q30)))) }
                                                                              have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q32 21 q25 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q32 16 q22 27 rfl rfl) (Tropic.Op.subRow q6 q22 q9)
                                                                              have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 22 _ 27 rfl rfl) q15 _
                                                                                (@Tropic.spot_intro q6 q32 4 q15 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) (@Tropic.Op.subRow q6 q9 q15))
                                                                              have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ q34
                                                                              have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 20 _ 27 rfl rfl) y _ (@Tropic.spot_intro q6 _ 2 y 27 rfl rfl) _ _
                                                                                (@Tropic.spot_intro q6 _ 16 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ y)) _ q35
                                                                              have q39 := @Iff.mp _ (Tropic.Good q6 true true q24) (Tropic.Op.leSub q6 q22 y) (@And.right _ _ hy)
                                                                              have q40 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q32 20 q24 27 rfl rfl) q39
                                                                              have q43 := fun (q41 : ¬Tropic.Good q6 true false q25) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q6 q9 q22) (@And.left _ _ (@Params.gaps_floorWide q2))
                                                                                (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q22 q9) (@Tropic.Step.sign_cover q6 q25 q41))
                                                                              have q44 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q32 21 q25 27 rfl rfl) (Classical.byContradiction q43)
                                                                              have q47 := fun (q45 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q6 q15 q9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q6 q9 q15) (@Tropic.Step.sign_cover q6 _ q45))
                                                                              have q48 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q32 22 _ 27 rfl rfl) (Classical.byContradiction q47)
                                                                              have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 21)) q44 (Tropic.Pack.spot (Nat.pow 27 22)) q48
                                                                              have q50 := Tropic.Lin.plus q6 q32 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q40 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21))
                                                                                (Tropic.Pack.spot (Nat.pow 27 22))) q49
                                                                              have q52 := fun (q13 : ¬Tropic.Cmp q6 q14 q15 y) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q32 2 y 27 rfl rfl) q13 :);
                                                                                have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q37 :);
                                                                                (Tropic.Lin.finish q6 q32 true q15 true (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro q6 _ 4 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21))
                                                                                   (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q50) 0 (@Tropic.checked q6 q32 _ 27 rfl rfl) (@Iff.mp _ _
                                                                                (@Tropic.Op.ltNot q6 _ q15) (@HB.ell_pos _)) :)
                                                                              let q54 := Tropic.Step.zero q6
                                                                              have q56 := fun (q53 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q54 q15) (HB.ell_pos (Slot.I s))
                                                                                (Tropic.Step.of_zero q6 q15 true q53)
                                                                              have q57 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q56
                                                                              let q58 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q11) q21) q19) q22
                                                                              have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q58)
                                                                              have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
                                                                              have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                                                              have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 2 y 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) (And.right
                                                                                (@And.left _ _ hy)) q57 q61
                                                                              have q65 := fun (q63 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q54 (Slot.t s))
                                                                                (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q63)
                                                                              have q66 := Tropic.Step.prod_nz q6 (Slot.t s) q15 q16 rfl q65 q56
                                                                              have q67 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 4 q15 27 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q32 5 q16 27 rfl rfl) rfl q66
                                                                              have q68 := Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.ofUnit _ _ q58 _ q67)
                                                                              have q71 := fun (q69 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q54 q31) (HB.a_pos (Slot.I s))
                                                                                (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q31 q17 rfl _ _) (@Tropic.Step.of_zero q6 q17 _ q69))
                                                                              have q72 := Tropic.Step.prod_nz q6 q16 q17 q18 (Tropic.Op.divRow q6 q16 q31) q66 q71
                                                                              have q73 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q32 5 q16 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) (Tropic.Op.divRow q6 q16 q31) q72
                                                                              have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 8 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q58 _ q19 q59)
                                                                              have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q19 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                              have q76 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q19)
                                                                                (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q58)
                                                                              have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q74 2) _ (Tropic.Mag.times _ _ _ _ q76 2)
                                                                              have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q73) _ q77
                                                                              have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 4 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 2 y 27 rfl rfl)
                                                                                (Classical.byContradiction q52) q56 (Tropic.Mag.twoMark q6 q58)
                                                                              have q80 := Tropic.spot_intro q6 q32 1 (Slot.nu s) 27 rfl rfl
                                                                              have q82 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 q20 _
                                                                                (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) q18 _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) _ _ q80 (@Tropic.Op.subRow q6 _ q18)))
                                                                              have q87 := @Iff.mp _ (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q17 q19) (@And.left _ _ (@And.right _ _ hs))
                                                                              have q88 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q32 23 q26 27 rfl rfl) q87
                                                                              have q93 := fun (q91 : Tropic.Good q6 true true q17) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q54 q31) (HB.a_pos (Slot.I s))
                                                                                (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q31 q17 rfl _ _) q91)
                                                                              have q95 := fun (q85 : ¬Tropic.Promo q6 true q17 q19) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q85 :);
                                                                                have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) q88 :);
                                                                                have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ q17 _ (@Tropic.Lin.radd q6 q32 q26 _ (@Tropic.spot_intro q6 q32 23 q26 27 rfl rfl) q19 _
                                                                                (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q17 _ (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) (@Tropic.Op.subRow q6 q17 q19))) _ q89 :);
                                                                                (Tropic.Lin.finish q6 q32 true q17 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))))) q90 0
                                                                                   (@Tropic.checked q6 q32 _ 27 rfl rfl) q93 :)
                                                                              have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                                                                              have q97 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q32 6 q17 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q96 q71
                                                                                (Tropic.Mag.twoMark q6 q58)
                                                                              have q100 := @Iff.mp _ (Tropic.Good q6 true true q27) (Tropic.Op.leSub q6 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
                                                                              have q101 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q32 24 q27 27 rfl rfl) q100
                                                                              have q105 := fun (q98 : ¬Tropic.Cmp q6 q14 (Slot.t s) q19) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) q98 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q99
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q32 _ _ _
                                                                                (@Tropic.Lin.radd q6 q32 q27 _ (@Tropic.spot_intro q6 q32 24 q27 27 rfl rfl) q19 _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 3
                                                                                (Slot.t s) 27 rfl rfl) (@Tropic.Op.subRow q6 _ q19))) _ q102 :);
                                                                                (Tropic.Lin.finish q6 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q103 0
                                                                                   (@Tropic.checked q6 q32 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q54 (Slot.t s)) (Slot.t_pos s)) :)
                                                                              have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 3 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q19 27 rfl rfl)
                                                                                (Classical.byContradiction q105) q65 (Tropic.Mag.twoMark q6 q58)
                                                                              have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 11 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) (@And.right _ _
                                                                                (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q58 _ q11 q60)
                                                                              have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 11 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                (@And.right _ _ (@Params.gaps_d q2))) q12 _ q111 (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                              have q113 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                              have q114 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q21 q9) (@Iff.refl _) (And.left (And.right q113))
                                                                              have q115 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl)
                                                                              have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ (@Tropic.Mag.plus q6 q32 q58 _ (@Tropic.Mag.marked q6 q32 q58 q21 _
                                                                                (@Tropic.spot_intro q6 q32 13 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q58 _ q21 (Tropic.Mag.leftMark _ _ _ _ q59))) _ (@Tropic.Mag.weak q6 q32 q58 q14 q21 _
                                                                                (Tropic.spot_intro q6 q32 12 q21 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 13 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q21)
                                                                                (@Tropic.Step.cmp_z q6 q11 q21 q9 q114) (Tropic.Mag.twoMark q6 q58)))
                                                                              have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 12 q21 27 rfl rfl) q114 q12 _ q116
                                                                                (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                              have q119 := Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q6 q32 14 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 15 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                                (@Tropic.Step.cmp_z q6 q21 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q113)))) (Tropic.Mag.twoMark q6 q58)
                                                                              have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q32 q58 _ _ (@Tropic.spot_intro q6 q32 15 _ 27 rfl rfl) (@Tropic.Mag.leftMark q6 q58 _ q23
                                                                                (Tropic.Mag.leftMark _ _ _ _ q60))) _ q119
                                                                              have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ q120
                                                                              have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 14 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                (@And.right _ _ (And.right q113))) q12 _ q121 (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                              have q123 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q22 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                              have q124 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q32 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q58 _ q22 (Tropic.Mag.rootMark q6 q58))
                                                                              have q125 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                              have q126 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q32 16 q22 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q32 17 _ 27 rfl rfl)
                                                                                (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q58)
                                                                              have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ (Tropic.Mag.plus _ _ _ _ q124 _ q126)
                                                                              have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 16 q22 27 rfl rfl) q123 q12 _ q127
                                                                                (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                              have q130 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                              have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q115) _ (@Tropic.Mag.plus q6 q32 q58 _ (@Tropic.Mag.marked q6 q32 q58 q23 _
                                                                                (@Tropic.spot_intro q6 q32 19 _ 27 rfl rfl) q61) _ (@Tropic.Mag.weak q6 q32 q58 q14 q23 _ (Tropic.spot_intro q6 q32 18 q23 27 rfl rfl) _ _
                                                                                (@Tropic.spot_intro q6 q32 19 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q23) (@Tropic.Step.cmp_z q6 q22 q23 q9 q130) (Tropic.Mag.twoMark q6 q58)))
                                                                              have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q32 18 q23 27 rfl rfl) q130 q12 _ q131
                                                                                (@Tropic.checked q6 q32 _ 27 rfl rfl)
                                                                              have q142 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q6 q32 _ (@Tropic.Lin.radd q6 q32 q29 _
                                                                                (@Tropic.spot_intro q6 q32 25 q29 27 rfl rfl) _ _ q80 q28 _ (@Tropic.spot_intro q6 q32 26 q28 27 rfl rfl) (@Tropic.Op.subRow q6 q28 _)) _
                                                                                (@Tropic.Lin.radd q6 q32 q20 _ (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) q18 _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) _ _ q80
                                                                                (@Tropic.Op.subRow q6 _ q18)))
                                                                              have q146 := fun (q144 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q54
                                                                                (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q144)
                                                                              have q149 := fun (q147 : ¬Tropic.Good q6 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q54 q15) (HB.ell_pos (Slot.I s))
                                                                                (Tropic.Step.sign_cover _ _ q147)
                                                                              have q150 := Tropic.Step.prod_sign q6 (Slot.t s) q15 q16 rfl false false (Classical.byContradiction q146) (Classical.byContradiction q149)
                                                                              let q151 := Tropic.Op.inv q6 q30
                                                                              have q153 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q6 q32 _ (@Tropic.Lin.radd q6 q32 _ _ (@Tropic.spot_intro q6 q32 27 _ 27 rfl rfl) q31 _
                                                                                (@Tropic.spot_intro q6 q32 28 q31 27 rfl rfl) q30 _ (Tropic.spot_intro q6 q32 29 q30 27 rfl rfl) (@Tropic.Op.subRow q6 q30 q31)))
                                                                              have q156 := fun (q154 : ¬Tropic.Good q6 true false q17) => @Iff.mp (0 < q31) (¬Tropic.Good q6 true true q31) (Tropic.Op.ltNot q6 q54 q31) (HB.a_pos (Slot.I s))
                                                                                (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q31 q17 rfl _ _) (@Tropic.Step.sign_cover q6 q17 q154))
                                                                              have q157 := Iff.mp (Tropic.Step.inv_good q6 q31 q17 rfl true false) (Classical.byContradiction q156)
                                                                              have q158 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q32 28 q31 27 rfl rfl) q157
                                                                              have q161 := fun (q159 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q31)) => Iff.mp (Tropic.Op.ltNot q6 q31 q30) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                                (@Tropic.Op.leSub q6 q30 q31) (@Tropic.Step.sign_cover q6 _ q159))
                                                                              have q162 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q32 27 _ 27 rfl rfl) (Classical.byContradiction q161)
                                                                              have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 28)) q158 (Tropic.Pack.spot (Nat.pow 27 27)) q162
                                                                              have q165 := fun (q152 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q32 true q30 false (Tropic.Pack.spot (Nat.pow 27 29))
                                                                                (Tropic.spot_intro q6 q32 29 q30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27))
                                                                                (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28))
                                                                                (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q163) 0 (@Tropic.checked q6 q32 _ 27 rfl rfl) q152
                                                                              have q166 := Iff.mpr (Tropic.Step.inv_good q6 q30 q151 rfl true false) (Classical.byContradiction q165)
                                                                              have q167 := Tropic.Step.prod_sign q6 q16 q151 q28 (Tropic.Op.divRow q6 q16 q30) false false q150 q166
                                                                              have q168 := fun (q143 : Tropic.Promo q6 false q20 q28) => Tropic.Step.promo_sign _ _ _ _ q143 q167
                                                                              have q169 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q32 26 q28 27 rfl rfl) q168
                                                                              have q170 := Tropic.Lin.plus _ _ _ _ _ q142 (Tropic.Pack.spot (Nat.pow 27 26)) q169
                                                                              have q171 := @Iff.mp _ (Tropic.Good q6 true true q29) (Tropic.Op.leSub q6 q28 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                                              have q172 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q32 25 q29 27 rfl rfl) q171
                                                                              have q186 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                              have q191 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q134 := (fun (q83 : Tropic.Cmp q6 q14 (Slot.nu s) q18) =>
                                                                                have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) q83 (@Tropic.Step.cmp_z q6 _ _ q9 q1)
                                                                                (Tropic.Mag.twoMark q6 q58) :); have q107 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q97 _ q106) :); have q108 := (Tropic.Mag.plus _ _ _ _
                                                                                (@Tropic.Mag.plus q6 q32 q58 _ (Tropic.Mag.times _ _ _ _ q76 2) _ q79) _ q107 :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q32 q58 _ q68 _
                                                                                (@Tropic.Mag.plus q6 q32 q58 _ (Tropic.Mag.ofUnit _ _ q58 _ q73) _ (Tropic.Mag.times _ _ _ _ q74 2))) _ q108 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ q80 q1 q12 _ q109 (@Tropic.checked q6 q32 _ 27 rfl rfl) :); have q118 := (Tropic.Mag.joinOut _ _ _ _
                                                                                (Tropic.Mag.joinOut _ _ _ _ q110 q112) q117 :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q122) q128 :); (Tropic.Mag.finish _ _
                                                                                (Tropic.Mag.joinOut _ _ _ _ q129 q132) :) :); have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) q134 :);
                                                                                have q139 := (fun (q81 : ¬Tropic.Cmp q6 q14 (Slot.nu s) q20) => have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) q81 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) q135 (Tropic.Pack.spot
                                                                                (Nat.pow 27 10)) q136 :); (Tropic.Lin.finish q6 q32 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 27 1)) q80 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q137) 0
                                                                                (@Tropic.checked q6 q32 _ 27 rfl rfl) (@Tropic.Step.cmp_z q6 _ _ q9 q1) :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ q80 _ _
                                                                                (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) (Classical.byContradiction q139) (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q58) :);
                                                                                have q178 := (fun (q175 : Tropic.Good q6 true false q20) => have q176 := (Tropic.Step.sign_zero _ _ q175 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q18)
                                                                                (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) (@Tropic.Step.cmp_z q6 _ _ q9 q1) q176 :) :);
                                                                                have q180 := (fun (q141 : ¬Tropic.Cmp q6 q14 q20 q18) => have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) q141 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q172
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q173 :); (Tropic.Lin.finish q6 q32 true q20 false (Tropic.Pack.spot (Nat.pow 27 10))
                                                                                (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q174) 0
                                                                                (@Tropic.checked q6 q32 _ 27 rfl rfl) q178 :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139)
                                                                                (@Tropic.Step.cmp_z q6 _ _ q9 q1) :); have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 10 q20 27 rfl rfl) _ _
                                                                                (Tropic.spot_intro q6 q32 7 q18 27 rfl rfl) (Classical.byContradiction q180) q181 (Tropic.Mag.twoMark q6 q58) :); have q183 := (Tropic.Mag.plus _ _ _ _ q97 _
                                                                                (Tropic.Mag.plus _ _ _ _ q106 _ q182) :); have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q140) _ q183 :);
                                                                                have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q78) _ q184 :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                (Tropic.spot_intro q6 q32 0 q9 27 rfl rfl) _ _ q80 q1 q12 _ q185 q186 :); have q188 := (Tropic.Mag.joinOut _ _ _ _
                                                                                (Tropic.Mag.joinOut _ _ _ _ q187 q112) q117 :); have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q122) q128 :);
                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q132) :)
                                                                              exact Classical.byContradiction q191))]
  have t : z.Pass s.mu y (z.powMat p e) := z.pass_power hs.mu hy.width (by unfold e; (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 := z.toParams
                                                                                      let q3 := q2.toSettings
                                                                                      let q4 := Scale.v q3.sharp
                                                                                      let q5 := y - Slot.mu s
                                                                                      let q6 : (Hy ℤ) := hnatCast (Params.step q2 p q5)
                                                                                      let q7 := Params.fare q2 p q6
                                                                                      let q8 := Slot.mu s + q7
                                                                                      have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                                      let q12 := Tropic.Step.two q11
                                                                                      let q13 := q8 - y
                                                                                      let q14 := max q13 0
                                                                                      let q15 := Tropic.Step.zero q11
                                                                                      let q16 := Tropic.Op.sub q11 q14 q15
                                                                                      let q18 : (Hy ℝ) := hnatCast q3.T
                                                                                      let q19 := q18 ^ 4
                                                                                      let q20 := Tropic.Step.one q11
                                                                                      have q21 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q18 q20) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                                                      have q23 := fun (q17 : Tropic.Good q11 false false q19) => have q22 := (@Iff.mp (Tropic.Good q11 false false q19) (Tropic.Good q11 false false q18)
                                                                                        (Tropic.Step.pow_zero_link q11 q18 q19 3 rfl) q17 :); (Tropic.Step.cmp_z _ _ _ _ q21 q22 :)
                                                                                      let q24 := Slot.t s * Slot.ell s
                                                                                      let q25 := HPrime.log p
                                                                                      let q26 : (Hy ℝ) := hnatCast q3.n
                                                                                      let q27 := hintCast q6 * q25 / q26
                                                                                      let q28 := Tropic.Op.sub q11 q14 q13
                                                                                      let q29 := max q5 0
                                                                                      let q30 := q25 / q26
                                                                                      let q31 := q29 + q30
                                                                                      let q32 := Params.floorWide q2
                                                                                      let q33 := Tropic.Op.sub q11 q32 y
                                                                                      let q34 := HB.ell (Slot.I s)
                                                                                      let q35 := Tropic.Op.sub q11 q20 q34
                                                                                      let q36 := Tropic.Op.sub q11 q32 q20
                                                                                      let q37 := Params.slotCap q2
                                                                                      let q38 := Tropic.Op.sub q11 (Slot.t s) q37
                                                                                      have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                      let q40 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                      let q41 := Tropic.Op.sub q11 q40 q25
                                                                                      let q42 := Tropic.Op.inv q11 q26
                                                                                      let q43 := q3.bar
                                                                                      let q44 := Scale.v q3.h
                                                                                      let q45 : (Tropic.Basis q11) := { base := 33, env := Tropic.fork q11 18 (Tropic.fork q11 8 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0
                                                                                                                          (fun h => q16) fun h => q15) (Tropic.fork q11 2 (fun h => q14) fun h => q24)) (Tropic.fork q11 5 (Tropic.fork q11 4
                                                                                                                          (fun h => q27) fun h => q8) (Tropic.fork q11 6 (fun h => q13) (Tropic.fork q11 7 (fun h => y) fun h => q28))))
                                                                                                                          (Tropic.fork q11 13 (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q5) fun h => Tropic.Op.sub q11 q29 q5)
                                                                                                                          (Tropic.fork q11 11 (fun h => q29) (Tropic.fork q11 12 (fun h => q30) fun h => q31))) (Tropic.fork q11 15
                                                                                                                          (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 q27 q31) fun h => Tropic.Op.sub q11 q5 q27) (Tropic.fork q11 16
                                                                                                                          (fun h => q33) (Tropic.fork q11 17 (fun h => q32) fun h => q35))))) (Tropic.fork q11 28 (Tropic.fork q11 23
                                                                                        (Tropic.fork q11 20 (Tropic.fork q11 19 (fun h => q34) fun h => q20) (Tropic.fork q11 21 (fun h => Tropic.Op.sub q11 q29 q15) (Tropic.fork q11 22
                                                                                        (fun h => q36) fun h => q38))) (Tropic.fork q11 25 (Tropic.fork q11 24 (fun h => q37) fun h => Slot.t s) (Tropic.fork q11 26 (fun h =>
                                                                                        Tropic.Step.cost q11 q37) (Tropic.fork q11 27 (fun h => q25) fun h => Tropic.Op.inv q11 2)))) (Tropic.fork q11 33 (Tropic.fork q11 30
                                                                                        (Tropic.fork q11 29 (fun h => q40) fun h => q41) (Tropic.fork q11 31 (fun h => q19) (Tropic.fork q11 32 (fun h => q26) fun h => q42)))
                                                                                        (Tropic.fork q11 35 (Tropic.fork q11 34 (fun h => q18) fun h => q43) (Tropic.fork q11 36 (fun h => q44) (Tropic.fork q11 37 (fun h =>
                                                                                        Tropic.Step.cost q11 q44) fun h => Scale.v q3.G))))) }
                                                                                      have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl)
                                                                                      let q47 := Scale.v q3.u
                                                                                      let q48 := Scale.v q3.r
                                                                                      let q49 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q4 q47) q37) (Scale.v
                                                                                        (Params.d q2))) q48) q44
                                                                                      have q50 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q46) 4
                                                                                      have q51 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q26 q19) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                                      have q52 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q45 32 q26 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 33 q42 33 rfl rfl) rfl
                                                                                        (Tropic.Step.cmp_z _ _ _ _ q51)
                                                                                      have q53 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q52)
                                                                                      have q56 := @Iff.mp _ (¬Tropic.Cmp q11 q47 q43 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                      have q57 := Tropic.Step.cmp_link q11 q48 q43 q20 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q56)
                                                                                      have q58 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q49 _ q48 (@Tropic.Mag.leftMark q11 q49 _ q44 (@Tropic.Mag.rootMark q11 q49)))
                                                                                      have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q58)
                                                                                      have q62 := Tropic.spot_intro q11 q45 28 (Tropic.Op.inv q11 2) 33 rfl rfl
                                                                                      have q63 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                                                                      have q64 := Tropic.Lin.rscale _ _ _ _ q62 _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ q63
                                                                                      have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q35 _ (@Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) q34 _
                                                                                        (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) q20 _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (@Tropic.Op.subRow q11 q20 q34))) _ q64
                                                                                      have q66 := Tropic.Op.scaleMul _ _ _ q40 _ _ (Tropic.Op.divRow q11 q20 2) (Tropic.Op.oneRow q11)
                                                                                      have q67 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q45 29 q40 33 rfl rfl) _ _ q62 _ _ q66
                                                                                      have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q67 2) _ (@Tropic.Lin.rzTimes q11 q45 _ (@Tropic.Lin.radd q11 q45 q41 _
                                                                                        (@Tropic.spot_intro q11 q45 30 q41 33 rfl rfl) q25 _ (Tropic.spot_intro q11 q45 27 q25 33 rfl rfl) q40 _ (Tropic.spot_intro q11 q45 29 q40 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q11 q40 q25)) 2)
                                                                                      have q69 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q68)
                                                                                      have q74 := fun (q72 : ¬Tropic.Good q11 true false q35) => @Iff.mp (q34 < 1) _ (Tropic.Op.ltNot q11 q34 q20) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                        (@Tropic.Op.leSub q11 q20 q34) (@Tropic.Step.sign_cover q11 q35 q72))
                                                                                      have q75 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) (Classical.byContradiction q74)
                                                                                      have q76 := @Iff.mp _ (Tropic.Good q11 true true q41) (Tropic.Op.leSub q11 q40 q25) (And.left (HPrime.log_bounds p))
                                                                                      have q77 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q11 q45 30 q41 33 rfl rfl) q76
                                                                                      have q78 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q77 2
                                                                                      have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 18)) q75 _ q78
                                                                                      have q82 := fun (q61 : ¬Tropic.Promo q11 true q34 q25) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q11 q45 27 q25 33 rfl rfl) q61 :); have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 33 27))) q70 2 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q69 _ q71) _ q79 :);
                                                                                        (Tropic.Lin.finish q11 q45 true q34 true (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18))
                                                                                           (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 33 28)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 20)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 33 28)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
                                                                                           (Nat.pow 33 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 33 27))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 33 30))) 2))) q80 0 (@Tropic.checked q11 q45 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q15 q34) (@HB.ell_pos _)) :)
                                                                                      have q83 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82)
                                                                                      have q86 := fun (q84 : Tropic.Good q11 false false q34) => @Iff.mp (0 < q34) (¬Tropic.Good q11 true true q34) (Tropic.Op.ltNot q11 q15 q34) (HB.ell_pos
                                                                                        (Slot.I s)) (Tropic.Step.of_zero q11 q34 true q84)
                                                                                      have q89 := fun (q87 : Tropic.Good q11 false false q42) => Tropic.Step.cmp_z _ _ _ _ q51 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q26 q42 rfl _ _) q87)
                                                                                      have q90 := Tropic.Step.prod_nz q11 q25 q42 q30 (Tropic.Op.divRow q11 q25 q26) (Tropic.Step.cmp_link _ q12 _ _ q83 q86) q89
                                                                                      have q91 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q45 27 q25 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 33 q42 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 12 q30 33 rfl rfl) (Tropic.Op.divRow q11 q25 q26) q90
                                                                                      have q94 := Tropic.Mag.ofUnit _ _ q49 _ (@Tropic.Mag.negUnit q11 q45 _ (@Tropic.Mag.ofPow q11 q45 q18 _
                                                                                        (@Tropic.spot_intro q11 q45 34 q18 33 rfl rfl) q19 _ (@Tropic.spot_intro q11 q45 31 q19 33 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q11 q4 q18 q20 q21)))
                                                                                      have q95 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q58)
                                                                                      have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 27 q25 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl)
                                                                                        (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q12 _ _ q83 q86) q95
                                                                                      have q100 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 4 q27 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 5 q8 33 rfl rfl) rfl
                                                                                      have q101 := Tropic.Lin.rzPlus _ _ _ q100 _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q13 _ (@Tropic.spot_intro q11 q45 6 q13 33 rfl rfl) y _
                                                                                        (@Tropic.spot_intro q11 q45 7 y 33 rfl rfl) q8 _ (Tropic.spot_intro q11 q45 5 q8 33 rfl rfl) (@Tropic.Op.subRow q11 q8 y)))
                                                                                      have q102 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q45 8 q28 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 6 q13 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 2 q14 33 rfl rfl) (Tropic.Op.subRow q11 q14 q13)
                                                                                      have q103 := Tropic.Lin.rzPlus _ _ _ q102 _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q16 _
                                                                                        (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) q15 _ (@Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) q14 _ (Tropic.spot_intro q11 q45 2 q14 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q11 q14 q15)))
                                                                                      have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q5 _ (@Tropic.spot_intro q11 q45 9 q5 33 rfl rfl) q24 _
                                                                                        (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) y _ (@Tropic.spot_intro q11 q45 7 y 33 rfl rfl) (@Tropic.Op.subRow q11 y q24))) _
                                                                                        (@Tropic.Lin.radd q11 q45 _ _ (@Tropic.spot_intro q11 q45 10 _ 33 rfl rfl) q5 _ (@Tropic.spot_intro q11 q45 9 q5 33 rfl rfl) q29 _
                                                                                        (@Tropic.spot_intro q11 q45 11 q29 33 rfl rfl) (@Tropic.Op.subRow q11 q29 q5))
                                                                                      have q105 := Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.rzPlus q11 q45 _ (@Tropic.Lin.radd q11 q45 q29 _
                                                                                        (@Tropic.spot_intro q11 q45 11 q29 33 rfl rfl) q30 _ (Tropic.spot_intro q11 q45 12 q30 33 rfl rfl) q31 _
                                                                                        (@Tropic.spot_intro q11 q45 13 q31 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q45 _ _ (@Tropic.spot_intro q11 q45 14 _ 33 rfl rfl) q31 _
                                                                                        (@Tropic.spot_intro q11 q45 13 q31 33 rfl rfl) q27 _ (Tropic.spot_intro q11 q45 4 q27 33 rfl rfl) (@Tropic.Op.subRow q11 q27 q31)))
                                                                                      have q106 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q101 _ q103) _ q105
                                                                                      have q107 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                                      have q108 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) q107
                                                                                      have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q45 _ q100) _ (@Tropic.Lin.rzPlus q11 q45 _ (@Tropic.Lin.radd q11 q45 q13 _
                                                                                        (Tropic.spot_intro q11 q45 6 q13 33 rfl rfl) y _ (@Tropic.spot_intro q11 q45 7 y 33 rfl rfl) q8 _ (Tropic.spot_intro q11 q45 5 q8 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q11 q8 y)) _ (@Tropic.Lin.rzNeg q11 q45 _ q102))
                                                                                      have q111 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 2 q14 33 rfl rfl) (Tropic.Op.subRow q11 q14 q15)
                                                                                      have q112 := Tropic.Lin.rzPlus _ _ _ q111 _ (@Tropic.Lin.rzPlus q11 q45 _ (@Tropic.Lin.radd q11 q45 q5 _
                                                                                        (@Tropic.spot_intro q11 q45 9 q5 33 rfl rfl) q24 _ (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) y _ (@Tropic.spot_intro q11 q45 7 y 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q11 y q24)) _ (@Tropic.Lin.radd q11 q45 _ _ (@Tropic.spot_intro q11 q45 15 _ 33 rfl rfl) q27 _
                                                                                        (Tropic.spot_intro q11 q45 4 q27 33 rfl rfl) q5 _ (@Tropic.spot_intro q11 q45 9 q5 33 rfl rfl) (@Tropic.Op.subRow q11 q5 q27)))
                                                                                      have q113 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q110 _ q112)
                                                                                      have q114 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                                      have q115 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) q114
                                                                                      have q116 := Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q115
                                                                                      have q119 := @Iff.mp (q5 ≤ q7) (Tropic.Good q11 true true (Tropic.Op.sub q11 q5 q27)) (Tropic.Op.leSub q11 q5 q27) (@And.left _ _ (@And.right _ _
                                                                                        (@Params.fare_step_trigger q2 p q5)))
                                                                                      have q120 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q11 q45 15 _ 33 rfl rfl) q119
                                                                                      have q126 := fun (q109 : ¬Tropic.Good q11 false false q28) => have q117 := (Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q11 q13 q15 q109) :);
                                                                                        have q118 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) q117 :); have q121 := (Tropic.Lin.plus _ _ _ _
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) q120 :); have q124 := (fun
                                                                                        (q122 : Tropic.Good q11 true true q28) => have q123 := (Tropic.Step.sign_zero _ q28 (Tropic.Op.maxX q11 q13 q15) q122 :); (q109 q123 :) :);
                                                                                        (Tropic.Lin.finish q11 q45 true q28 true (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro q11 q45 8 q28 33 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                                                           (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 33 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
                                                                                           (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q116 _ q121) 0 (@Tropic.checked q11 q45 _ 33 rfl rfl) q124 :)
                                                                                      have q127 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q126)
                                                                                      have q128 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q11 q45 8 q28 33 rfl rfl) q127
                                                                                      have q129 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 1)) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q128
                                                                                      have q130 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q106) _ q129
                                                                                      have q133 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q45 16 q33 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 7 y 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) (Tropic.Op.subRow q11 q32 y)
                                                                                      have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q45 9 q5 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 7 y 33 rfl rfl) (Tropic.Op.subRow q11 y q24)
                                                                                      have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q35 _ (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) q34 _
                                                                                        (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) q20 _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (@Tropic.Op.subRow q11 q20 q34))) _ q134
                                                                                      have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q45 _ _ (@Tropic.spot_intro q11 q45 21 _ 33 rfl rfl) q15 _
                                                                                        (Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) q29 _ (@Tropic.spot_intro q11 q45 11 q29 33 rfl rfl) (@Tropic.Op.subRow q11 q29 q15)) _
                                                                                        (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q36 _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) q20 _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q32 _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) (@Tropic.Op.subRow q11 q32 q20)))
                                                                                      have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 _ _ (@Tropic.spot_intro q11 q45 10 _ 33 rfl rfl) q5 _
                                                                                        (Tropic.spot_intro q11 q45 9 q5 33 rfl rfl) q29 _ (@Tropic.spot_intro q11 q45 11 q29 33 rfl rfl) (@Tropic.Op.subRow q11 q29 q5))) _ q136
                                                                                      have q138 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q133 _ q135) _ q137
                                                                                      have q139 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) q114
                                                                                      have q140 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q138) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q139
                                                                                      have q143 := fun (q141 : ¬Tropic.Good q11 true false q34) => @Iff.mp (0 < q34) (¬Tropic.Good q11 true true q34) (Tropic.Op.ltNot q11 q15 q34) (HB.ell_pos
                                                                                        (Slot.I s)) (Tropic.Step.sign_cover _ _ q141)
                                                                                      have q144 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) (Classical.byContradiction q143)
                                                                                      have q146 := @Iff.mp _ (¬Tropic.Cmp q11 q37 q32 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                      have q147 := Tropic.spot_intro q11 q45 25 (Slot.t s) 33 rfl rfl
                                                                                      have q150 := fun (q148 : Tropic.Good q11 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q11 true true (Slot.t s))
                                                                                        (Tropic.Op.ltNot q11 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q11 (Slot.t s) true q148)
                                                                                      have q151 := Tropic.Step.prod_nz q11 (Slot.t s) q34 q24 rfl q150 q86
                                                                                      have q152 := Tropic.Mag.ofMul _ _ _ _ q147 _ _ (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) rfl q151
                                                                                      let q153 := Tropic.Mag.join q11 q37 q47
                                                                                      have q154 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q153)
                                                                                      have q155 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q45 26 _ 33 rfl rfl) q154
                                                                                      have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q153 _ q152) _ q155
                                                                                      have q157 := @Iff.mp _ (¬Tropic.Cmp q11 q47 q37 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                      have q158 := Tropic.spot_intro q11 q45 26 (Tropic.Step.cost q11 q37) 33 rfl rfl
                                                                                      have q159 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) _ _ q158 (Tropic.Step.cost_lb q11 q37)
                                                                                        (Tropic.Step.cmp_z _ _ _ _ q157) (Tropic.Mag.twoMark q11 q153)
                                                                                      have q160 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q153)
                                                                                      have q161 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 27 q25 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl)
                                                                                        (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q12 _ _ q83 q86) q160
                                                                                      have q162 := Tropic.Mag.plus _ _ _ _ q156 _ (Tropic.Mag.plus _ _ _ _ q159 _ q161)
                                                                                      have q163 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 27 q25 33 rfl rfl) q83 q86
                                                                                        (Tropic.Mag.twoMark q11 q153)
                                                                                      have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q35 _ (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) q34 _
                                                                                        (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) q20 _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (@Tropic.Op.subRow q11 q20 q34))) _
                                                                                        (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q36 _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) q20 _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q32 _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) (@Tropic.Op.subRow q11 q32 q20)))
                                                                                      have q167 := @Iff.mp _ (¬Tropic.Cmp q11 q47 q32 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                      have q172 := fun (q166 : Tropic.Cmp q11 q12 q32 q34) => have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) q166 (Tropic.Step.cmp_z _ _ _ _ q167) (Tropic.Mag.twoMark q11 q153) :);
                                                                                        have q169 := (Tropic.Mag.plus _ _ _ _ q161 _ (Tropic.Mag.plus _ _ _ _ q163 _ q168) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) q146 q57 _ q169
                                                                                        (@Tropic.checked q11 q45 _ 33 rfl rfl) :); have q171 := (Tropic.Mag.joinOut _ _ _ _ q170 (@Tropic.Mag.forceOut q11 q45 q153 q47 q20 _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q37 _ (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) q157 q57 _ (@Tropic.Mag.plus q11 q45 q153 _
                                                                                        (@Tropic.Mag.ofUnit q11 q45 q153 _ q46) _ (@Tropic.Mag.plus q11 q45 q153 _ q155 _ q159)) (@Tropic.checked q11 q45 _ 33 rfl rfl)) :);
                                                                                        (Tropic.Mag.finish _ _ q171 :)
                                                                                      have q173 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) q172
                                                                                      have q174 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q32 _ q165) (Tropic.Pack.spot (Nat.pow 33 19)) q173
                                                                                      have q177 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q35 _
                                                                                        (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) q34 _ (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) q20 _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q11 q20 q34)))
                                                                                      have q179 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) (Classical.byContradiction q143)
                                                                                      have q183 := fun (q181 : Tropic.Good q11 true true q35) => @Iff.mp (q34 < 1) _ (Tropic.Op.ltNot q11 q34 q20) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                        (@Tropic.Op.leSub q11 q20 q34) q181)
                                                                                      have q185 := fun (q176 : ¬Tropic.Cmp q11 q12 q35 q20) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q176 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) q178
                                                                                        (Tropic.Pack.spot (Nat.pow 33 19)) q179 :); (Tropic.Lin.finish q11 q45 true q35 true (Tropic.Pack.spot (Nat.pow 33 18))
                                                                                                                                       (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 19)))
                                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.spot (Nat.pow 33 19))))
                                                                                                                                       (Tropic.Lin.plus _ _ _ _ _ q177 _ q180) 0 (@Tropic.checked q11 q45 _ 33 rfl rfl) q183 :)
                                                                                      have q189 := fun (q186 : Tropic.Good q11 false false q35) => have q187 := (@Iff.mpr _ (Tropic.Good q11 true true q35) (Tropic.Op.leSub q11 q20 q34)
                                                                                        (Tropic.Step.of_zero _ _ true q186) :); (@Iff.mp (q34 < 1) _ (Tropic.Op.ltNot q11 q34 q20) (Slot.ell_lt s) q187 :)
                                                                                      have q190 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl)
                                                                                        (Classical.byContradiction q185) q189 (Tropic.Mag.twoMark q11 q37)
                                                                                      have q193 := fun (q175 : Tropic.Cmp q11 q12 q32 q35) => have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) q175 (Tropic.Step.cmp_z _ _ _ _ q167) (Tropic.Mag.twoMark q11 q37) :);
                                                                                        have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) q146 q57 _
                                                                                        (Tropic.Mag.plus _ _ _ _ q190 _ q191) (@Tropic.checked q11 q45 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :)
                                                                                      have q194 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) q193
                                                                                      have q198 := fun (q164 : ¬Tropic.Cmp q11 q12 q32 q36) => have q195 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                        (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) q164 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 18)) q194 (Tropic.Pack.spot
                                                                                        (Nat.pow 33 22)) q195 :); (Tropic.Lin.finish q11 q45 false q32 false (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 33 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22))
                                                                                                                     (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))))) (Tropic.Pack.spot
                                                                                                                     (Nat.pow 33 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 22))))
                                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q174 _ q196) 0 (@Tropic.checked q11 q45 _ 33 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q167) :)
                                                                                      have q199 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl)
                                                                                        (Classical.byContradiction q198) (Tropic.Step.cmp_z _ _ _ _ q167) (Tropic.Mag.twoMark q11 q153)
                                                                                      have q203 := fun (q200 : Tropic.Good q11 false false q36) => have q201 := (@Iff.mpr _ (Tropic.Good q11 true true q36) (Tropic.Op.leSub q11 q32 q20)
                                                                                        (Tropic.Step.of_zero _ _ true q200) :); (@Iff.mp (1 < q32) _ (Tropic.Op.ltNot q11 q20 q32) (And.left (Params.gaps_floorWide q2)) q201 :)
                                                                                      have q207 := @Iff.mp _ (Tropic.Good q11 true true q38) (Tropic.Op.leSub q11 (Slot.t s) q37) (@And.right _ _ (@And.right _ _ hs))
                                                                                      have q208 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q11 q45 23 q38 33 rfl rfl) q207
                                                                                      have q212 := fun (q205 : ¬Tropic.Promo q11 true (Slot.t s) q37) => have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) q205 :); have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))) q206
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))) q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q45 _ _ _
                                                                                        (@Tropic.Lin.radd q11 q45 q38 _ (@Tropic.spot_intro q11 q45 23 q38 33 rfl rfl) q37 _ (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) _ _ q147
                                                                                        (@Tropic.Op.subRow q11 _ q37))) _ q209 :); (Tropic.Lin.finish q11 q45 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 25)) q147 (Tropic.Pack.plus
                                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 24)))
                                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                      (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))))) q210 0
                                                                                                                                      (@Tropic.checked q11 q45 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q15 (Slot.t s))
                                                                                        (Slot.t_pos s)) :)
                                                                                      have q213 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q212)
                                                                                      have q214 := Tropic.Mag.weak _ _ _ q12 _ _ q147 _ _ (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) q213 q150 (Tropic.Mag.twoMark q11 q153)
                                                                                      have q218 := fun (q145 : Tropic.Cmp q11 q12 q36 q24) => have q204 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) q145 q203 (Tropic.Mag.twoMark q11 q153) :); have q215 := (Tropic.Mag.plus _ _ _ _
                                                                                        (Tropic.Mag.plus _ _ _ _ q163 _ q199) _ (Tropic.Mag.plus _ _ _ _ q204 _ q214) :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) q146 q57 _ (Tropic.Mag.plus _ _ _ _ q162 _ q215)
                                                                                        (@Tropic.checked q11 q45 _ 33 rfl rfl) :); have q217 := (Tropic.Mag.joinOut _ _ _ _ q216 (@Tropic.Mag.forceOut q11 q45 q153 q47 q20 _
                                                                                        (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q37 _ (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) q157 q57 _ (@Tropic.Mag.plus q11 q45 q153 _
                                                                                        (@Tropic.Mag.ofUnit q11 q45 q153 _ q46) _ (@Tropic.Mag.plus q11 q45 q153 _ q155 _ q159)) (@Tropic.checked q11 q45 _ 33 rfl rfl)) :);
                                                                                        (Tropic.Mag.finish _ _ q217 :)
                                                                                      have q219 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q45 3 q24 33 rfl rfl) q218
                                                                                      have q220 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 19)) q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q219
                                                                                      have q221 := @Iff.mp _ (Tropic.Good q11 true true q33) (Tropic.Op.leSub q11 q32 y) (@And.right _ _ hy)
                                                                                      have q222 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q11 q45 16 q33 33 rfl rfl) q221
                                                                                      have q223 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q11 q45 18 q35 33 rfl rfl) (Classical.byContradiction q74)
                                                                                      have q224 := Tropic.Lin.plus q11 q45 true q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q222 (Tropic.Pack.spot (Nat.pow 33 18)) q223
                                                                                      have q225 := Tropic.Lin.ofGood _ _ true q36 false _ _ (@Tropic.spot_intro q11 q45 10 _ 33 rfl rfl) (Tropic.Op.maxX q11 q5 q15)
                                                                                      have q231 := fun (q229 : Tropic.Good q11 true true q36) => @Iff.mp (1 < q32) _ (Tropic.Op.ltNot q11 q20 q32) (And.left (Params.gaps_floorWide q2))
                                                                                        (@Iff.mpr _ _ (Tropic.Op.leSub q11 q32 q20) q229)
                                                                                      have q233 := fun (q132 : ¬Tropic.Cmp q11 q12 q36 (Tropic.Op.sub q11 q29 q15)) => have q226 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                        (@Tropic.spot_intro q11 q45 21 _ 33 rfl rfl) q132 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 10)) q225 (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 21))) q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q140 _ q220) _
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q224 _ q227) :); (Tropic.Lin.finish q11 q45 true q36 true (Tropic.Pack.spot (Nat.pow 33 22))
                                                                                                                                       (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 22)) (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 33 17)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))
                                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
                                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21)))))) q228 0
                                                                                                                                       (@Tropic.checked q11 q45 _ 33 rfl rfl) q231 :)
                                                                                      have q235 := fun (q131 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q29 q5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q233) q203
                                                                                        (Tropic.Op.maxComp q11 q5 q15 q131)
                                                                                      have q236 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q235)
                                                                                      have q237 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q11 q45 10 _ 33 rfl rfl) q236
                                                                                      have q239 := @Iff.mp (q7 ≤ q31) (Tropic.Good q11 true true (Tropic.Op.sub q11 q27 q31)) (Tropic.Op.leSub q11 q27 q31) (@And.right _ _ (@And.right _ _
                                                                                        (@Params.fare_step_trigger q2 p q5)))
                                                                                      have q240 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q11 q45 14 _ 33 rfl rfl) q239
                                                                                      have q251 := Tropic.checked q11 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 33 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 20)) 4) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27))
                                                                                        (Tropic.Pack.spot (Nat.pow 33 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 34)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 33 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 0))))))))) 33 rfl rfl
                                                                                      have q253 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q46) _ (@Tropic.Mag.plus q11 q45 q49 _ (@Tropic.Mag.marked q11 q45 q49 q37 _ q158
                                                                                        (@Tropic.Mag.rightMark q11 q49 _ q37 q58)) _ (@Tropic.Mag.weak q11 q45 q49 q12 q37 _ (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) _ _ q158
                                                                                        (Tropic.Step.cost_lb q11 q37) (Tropic.Step.cmp_z _ _ _ _ q157) (Tropic.Mag.twoMark q11 q49)))
                                                                                      have q254 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 24 q37 33 rfl rfl) q157 q57 _ q253 (@Tropic.checked q11 q45 _ 33 rfl rfl)
                                                                                      have q256 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q11 q45 16 q33 33 rfl rfl) q221
                                                                                      have q259 := fun (q257 : ¬Tropic.Good q11 true false q36) => @Iff.mp (1 < q32) _ (Tropic.Op.ltNot q11 q20 q32) (And.left (Params.gaps_floorWide q2))
                                                                                        (@Iff.mpr _ _ (Tropic.Op.leSub q11 q32 q20) (@Tropic.Step.sign_cover q11 q36 q257))
                                                                                      have q260 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) (Classical.byContradiction q259)
                                                                                      have q261 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 18)) q75 (Tropic.Pack.spot (Nat.pow 33 22)) q260
                                                                                      have q262 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q256 _ q261
                                                                                      have q266 := fun (q255 : ¬Tropic.Cmp q11 q12 q34 y) => have q263 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                        (Tropic.spot_intro q11 q45 7 y 33 rfl rfl) q255 :); have q264 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q45 _ q34 _
                                                                                        (@Tropic.Lin.rzPlus q11 q45 _ q133 _ q165)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q263 :);
                                                                                        (Tropic.Lin.finish q11 q45 true q34 true (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.spot_intro q11 q45 19 q34 33 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))))))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Lin.plus _ _ _ _ _ q264 _ q262) 0
                                                                                           (@Tropic.checked q11 q45 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q15 q34) (HB.ell_pos (Slot.I s))) :)
                                                                                      have q267 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q266) q86
                                                                                      have q268 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q49 _ q48 (@Tropic.Mag.leftMark q11 q49 _ q44 (@Tropic.Mag.rootMark q11 q49)))
                                                                                      have q269 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 7 y 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (@And.right _ _
                                                                                        (@And.left _ _ hy)) q267 q268
                                                                                      have q270 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl)
                                                                                        (Classical.byContradiction q198) (Tropic.Step.cmp_z _ _ _ _ q167) (Tropic.Mag.twoMark q11 q49)
                                                                                      have q272 := Tropic.Lin.rzPlus _ _ _ q133 _ (@Tropic.Lin.rzNeg q11 q45 _ (@Tropic.Lin.radd q11 q45 q36 _
                                                                                        (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) q20 _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q32 _ (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q11 q32 q20)))
                                                                                      have q275 := fun (q273 : ¬Tropic.Good q11 true false q20) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q273)
                                                                                      have q276 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (Classical.byContradiction q275)
                                                                                      have q277 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q272) (Tropic.Pack.spot (Nat.pow 33 20)) q276
                                                                                      have q281 := fun (q271 : ¬Tropic.Cmp q11 q12 q36 y) => have q278 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                        (Tropic.spot_intro q11 q45 7 y 33 rfl rfl) q271 :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q278
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q222 :);
                                                                                        (Tropic.Lin.finish q11 q45 true q36 true (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22))
                                                                                           (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))))) (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q277 _ q279) 0 (@Tropic.checked q11 q45 _ 33 rfl rfl) q231 :)
                                                                                      have q282 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 22 q36 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 7 y 33 rfl rfl)
                                                                                        (Classical.byContradiction q281) q203 (Tropic.Mag.twoMark q11 q49)
                                                                                      have q283 := Tropic.Mag.plus _ _ _ _ q269 _ (Tropic.Mag.plus _ _ _ _ q270 _ q282)
                                                                                      have q284 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 17 q32 33 rfl rfl) q146 q57 _ q283 (@Tropic.checked q11 q45 _ 33 rfl rfl)
                                                                                      have q286 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 35 q43 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (@And.right _ _
                                                                                        (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q56) (@Tropic.Mag.rightMark q11 q49 _ q48 (@Tropic.Mag.leftMark q11 q49 _ q44
                                                                                        (@Tropic.Mag.rootMark q11 q49)))
                                                                                      have q287 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 35 q43 33 rfl rfl) (@Iff.mp _ _
                                                                                        (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q57 _ q286 (@Tropic.checked q11 q45 _ 33 rfl rfl)
                                                                                      have q288 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q45 37 _ 33 rfl rfl) (@Tropic.Mag.rightMark q11 q49 _ q44 (@Tropic.Mag.rootMark q11 q49))
                                                                                      have q289 := @Iff.mp _ (¬Tropic.Cmp q11 q48 q44 q20) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                                                      have q290 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q45 36 q44 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q45 37 _ 33 rfl rfl)
                                                                                        (Tropic.Step.cost_lb q11 q44) (Tropic.Step.cmp_z _ _ _ _ q289) (Tropic.Mag.twoMark q11 q49)
                                                                                      have q291 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q46) _ (Tropic.Mag.plus _ _ _ _ q288 _ q290)
                                                                                      have q292 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 36 q44 33 rfl rfl) (@Iff.mp _ _
                                                                                        (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q57 _ q291 (@Tropic.checked q11 q45 _ 33 rfl rfl)
                                                                                      have q294 := @Iff.mp _ (¬Tropic.Cmp q11 q44 (Scale.v q3.G) q20) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                                                      have q295 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 q45 38 _ 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) (@And.right _ _
                                                                                        (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q294) q59
                                                                                      have q296 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q45 38 _ 33 rfl rfl) (@Iff.mp _ _
                                                                                        (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q57 _ q295 (@Tropic.checked q11 q45 _ 33 rfl rfl)
                                                                                      have q300 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q11 q45 1 q15 33 rfl rfl) rfl
                                                                                      have q304 := fun (q1 : ¬AlmostLE q4 q8 y) => have q55 := (fun (q54 : ¬Tropic.Cmp q11 q4 q20 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :);
                                                                                        have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 2 q14 33 rfl rfl)
                                                                                        (Classical.byContradiction q55) q57 q59 :); have q92 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.ofUnit _ _ q49 _ q91) :);
                                                                                        have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q53) _ q92 :); have q97 := (Tropic.Step.cmp_link _ _ _ _
                                                                                        (Classical.byContradiction q55) q57 :); have q298 := (fun (q9 : Tropic.Cmp q11 q12 q14 q16) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q11 q45 2 q14 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) q9 q97 (Tropic.Mag.twoMark q11 q49) :); have q245 := (fun
                                                                                        (q243 : Tropic.Good q11 true true q16) => have q244 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q11 q13 q15) q243 :);
                                                                                        (Tropic.Step.cmp_link _ _ _ _ q9 q97 q244 :) :); have q247 := (fun (q99 : ¬Tropic.Cmp q11 q12 q16 q30) =>
                                                                                        have q238 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q45 12 q30 33 rfl rfl) q99 :); have q241 := (Tropic.Lin.plus _ _ _ _
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q238 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q240 :);
                                                                                        have q242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q237 _ q241 :); (Tropic.Lin.finish q11 q45 true q16 true
                                                                                        (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                                                        (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
                                                                                        (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
                                                                                        (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q242) 0 (@Tropic.checked q11 q45 _ 33 rfl rfl) q245 :) :);
                                                                                        have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) _ _ (Tropic.spot_intro q11 q45 12 q30 33 rfl rfl)
                                                                                        (Classical.byContradiction q247) (Tropic.Step.cmp_link _ _ _ _ q9 q97) (Tropic.Mag.twoMark q11 q49) :); have q249 := (Tropic.Mag.plus _ _ _ _
                                                                                        (@Tropic.Mag.times q11 q45 q49 _ (@Tropic.Mag.strong q11 q45 q49 q4 q20 _ (Tropic.spot_intro q11 q45 20 q20 33 rfl rfl) q18 _
                                                                                        (@Tropic.spot_intro q11 q45 34 q18 33 rfl rfl) q21 q57) 4) _ (Tropic.Mag.plus _ _ _ _ q98 _ q248) :); have q250 := (Tropic.Mag.plus _ _ _ _
                                                                                        (Tropic.Mag.plus _ _ _ _ q94 _ q96) _ q249 :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q45 31 q19 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q11 q45 32 q26 33 rfl rfl) q51 q23 _ (Tropic.Mag.plus _ _ _ _ q93 _ q250) q251 :); have q285 := (Tropic.Mag.joinOut _ _ _ _
                                                                                        (Tropic.Mag.joinOut _ _ _ _ q252 q254) q284 :); have q293 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q285 q287) q292 :);
                                                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q293 q296) :) :); have q299 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                        (Tropic.spot_intro q11 q45 0 q16 33 rfl rfl) q298 :); have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q300
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q299 :); have q302 := (Tropic.Lin.plus _ _ _ _ _
                                                                                        (Tropic.Lin.ofZero _ _ false q14 _ q111) _ q301 :);
                                                                                        (Tropic.Lin.finish q11 q45 false q14 true (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro _ _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) q302 0
                                                                                           (@Tropic.checked q11 q45 _ 33 rfl rfl) q97 :)
                                                                                      exact Classical.byContradiction q304))
  have r := z.vx_rebate hp t (b.guard_gen hs hy.width t (z.full_powMat ..))
  rw [b.syncU.flat_restrict _,zero_add] at r
  apply le_trans (b.wind_gap hs hp he)
  refine le_trans ?_ r
  refine le_trans ?_ ((z.ey₂ s p y).leak_image_le ..)
  rw [← b.syncU.ey₂_eq hs hp hy]
  apply Sub.leak_anti_right
  rw [Hom.image_sup,← Hom.image_comp,z.ey₂_vy₂ hs hp t, Hom.image_comp]
  refine sup_le ((Hom.image_le_range ..).trans le_sup_right) (le_trans ?_ le_sup_left)
  rw [Hom.image_le, ← b.syncL.ev_red hs hp hy]
  exact z.onDouble_mono p inf_le_left

end Span

end OAI.NumberTheory.RankCircuits.Square
