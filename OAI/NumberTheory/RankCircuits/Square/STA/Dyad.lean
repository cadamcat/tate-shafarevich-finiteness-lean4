-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.MaskPole

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

private theorem thicken {n x : ℝ} (hn : 0 < n) (hx : 0 < x) :
    ∃ y, x ≤ y ∧ y ≤ 2*x ∧ ∃ k : ℕ, ⌈n*y⌉₊ = 2^k := by
  rcases le_total (n*x) 1 with h|h
  · refine ⟨x,le_rfl,by linarith,0,?_⟩
    simpa [Nat.ceil_eq_iff] using And.intro (mul_pos hn hx) h
  obtain ⟨k,l,r⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
  refine ⟨2^(k+1)/n,(le_div_iff₀' hn).mpr r.le,(div_le_iff₀' hn).mpr ?_,k+1,?_⟩
  · rw [pow_succ]; linarith
  · rw [mul_div_cancel₀ _ hn.ne']
    simpa using Nat.ceil_natCast (R := ℝ) (2^(k+1))

theorem dyad_above (s : Slot) : ∃ t, s ≤ t ∧ t.I = s.I ∧ t.t ≤ 2*s.t ∧ z.Dyad t := by
  have hn : 0 < (z.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast z.n
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  have q4 := Tropic.Op.ltNot ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }) q2
                                  have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true q2) q4 (@Iff.mp _ _ q4 (@And.left _ _ (@Settings.on_n _)))
                                  exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))
  unfold Dyad
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → ∀ (s : Stamp), ∃ (t : Stamp), s ≤ t ∧ t.toBand = s.toBand ∧ t.t ≤ Nat.cast (nat_lit 2) * s.t ∧ ∃ (k : ℕ), Stamp.m t capture = Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.n
      have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q55 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q53 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q6 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q52 := (fun (q10 : Reidx q1)
        (q11 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q10.run i)))) => have q50 := (fun (q12 : ShelfModel.Sample → Stamp) (q13 : Rep q10.stage s q12) => have q45 := (fun (q14 : Slot) (q15 : Reidx q10.stage)
        (q16 : ShelfModel.Sample → Stamp) (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q12 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q13 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q14 _ q16 q18 q17 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q14 _ q16 (@Transfer.Prog.models_empty q15.stage) q17 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q14) _ q21 :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q18 :); have q24 := (Transfer.tr_eq _ _ (Slot.I q14) (Slot.I s) _ _ q22 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q14) _ q21 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t q14) _ (fun i => (q16 i).t) (@Transfer.Prog.models_empty q15.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i =>
        Nat.cast 2) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℝ (Nat.cast 2)) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q18 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (Slot.t s) _ (fun i => (q12 (q15.run i)).t) q28 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (Slot.t s)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (2 * Slot.t s) _ (fun i => Nat.cast 2 * (q12 (q15.run i)).t) q26 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q42 := (fun (q34 : NSA.Obj.El (fixed ℕ)) (q35 : Reidx q15.stage)
        (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q14 _ (fun i => q16 (q35.run i)) (@Transfer.Prog.models_empty q35.stage)
        (Rep.reidx q17 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q10.run (q15.run (q35.run i)))) q38 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q10) q15) q35) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 q14 q4) _ q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q34) _
        (@Transfer.Prog.models_push _ _ _ _ _ q34 _ q36 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std _ ℕ _)) q37) :); (Transfer.tr_eq _ _
        (Slot.m q14 q4) _ _ _ q40 q41 :) :); have q43 := (@Transfer.tr_ex q15.stage (fixed ℕ) (fun i => ℕ) ((fun k => Slot.m q14 q4 = 2 ^ k : (NSA.Obj.El (fixed ℕ) → Prop)) :) (fun i k => Stamp.m (q16 i) (q2 (q10.run
        (q15.run i))) = Nat.cast 2 ^ k :) (@Transfer.tr_std q15.stage Type ℕ) q42 :); have q44 := (Transfer.tr_and _ _ _ _ q24 (Transfer.tr_and _ _ _ _ q33 q43) :); (Transfer.tr_and _ _ _ _ q20 q44 :) :); have q46 := (Transfer.tr_ex _ _
        (fun (t : Slot) => s ≤ t ∧ Slot.I t = Slot.I s ∧ Slot.t t ≤ OfNat.ofNat (nat_lit 2) * Slot.t s ∧ ∃ (k : NSA.Obj.El (fixed ℕ)), Slot.m t q4 = OfNat.ofNat (nat_lit 2) ^ k :) (fun i t =>
        q12 i ≤ t ∧ t.toBand = (q12 i).toBand ∧ t.t ≤ Nat.cast 2 * (q12 i).t ∧ ∃ k, Stamp.m t (q2 (q10.run i)) = Nat.cast 2 ^ k :) (@Transfer.tr_std q10.stage Type Stamp) q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 _ (q11 q47)
        (q12 q47) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type Stamp) q50 :) :); (Transfer.dischargeProof _ _ _ hn _ q9 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :)
      exact Transfer.doneClose _ _ q55); clear s hn; intro capture hn s)
  obtain ⟨y,l,u,d⟩ := thicken hn s.t_pos
  exact ⟨⟨s.toBand,y,s.t_pos.trans_le l,s.b_le⟩,⟨by exact fun _ h => h,l⟩,rfl,u,d⟩

theorem dyad_above_cost {s : Slot} (hs : s.Mod z.u) :
    ∃ t, s ≤ t ∧ t.Mod z.u ∧ z.tax t ≤ 4 * z.tax s ∧ z.Dyad t := by
  obtain ⟨t,h,i,j,d⟩ := z.dyad_above s
  refine ⟨t,h,?_,?_,d⟩
  · unfold Slot.Mod Slot.a
    rw [i]; (set_option backward.isDefEq.respectTransparency false in
             let q2 := z.toSettings
             let q3 := q2.u
             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
             let q7 := Tropic.Step.one q6
             have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (Tropic.Step.two q6) (Scale.v q2.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
             have q11 := Tropic.Step.cmp_link q6 (Scale.v q2.sharp) (Scale.v q2.G) q7 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
             let q13 := Tropic.Step.zero q6
             have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q12)
             have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t t) (Tropic.fork q6 2 (fun h => Slot.t s) (Tropic.fork q6 3 (fun h => 2 * Slot.t s) fun h =>
               Tropic.Op.sub q6 (Slot.t t) (2 * Slot.t s))) }) 2 (Slot.t s) 11 rfl rfl
             have q18 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t t) (Tropic.fork q6 2 (fun h => Slot.t s) (Tropic.fork q6 3 (fun h => 2 * Slot.t s) fun h =>
               Tropic.Op.sub q6 (Slot.t t) (2 * Slot.t s))) }) 0 q7 11 rfl rfl
             have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (And.right (@And.right _ _ hs)) q15 (Tropic.Mag.rootMark q6 (Scale.v q3))
             have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) _ _ q17 1 2 (@Tropic.Op.scaleMul q6 _ _ _ 1 2 rfl (@Tropic.Op.castRow q6 2)))
             have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _))
             have q24 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t t) (Tropic.fork q6 2 (fun h => Slot.t s) (Tropic.fork q6 3 (fun h => 2 * Slot.t s) fun h =>
               Tropic.Op.sub q6 (Slot.t t) (2 * Slot.t s))) }) 4 (Tropic.Op.sub q6 (Slot.t t) (2 * Slot.t s)) 11 rfl rfl
             have q25 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) (2 * Slot.t s))) (Tropic.Op.leSub q6 (Slot.t t) (2 * Slot.t s)) j
             have q29 := fun (q20 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) (Slot.t t) (Slot.t s)) => have q23 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
               (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q20) 2 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ q24 q25) :);
               have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.t t) _ q22) _ q26 :);
               (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t t) (Tropic.fork q6 2 (fun h => Slot.t s) (Tropic.fork q6 3 (fun h => 2 * Slot.t s) fun h => Tropic.Op.sub q6
                  (Slot.t t) (2 * Slot.t s))) }) true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                  (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q27 0
                  (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q13 _) (@Slot.t_pos t)) :)
             have q32 := fun (q30 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q13 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q6 (Slot.t t) true q30)
             have q33 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t t) (Tropic.fork q6 2 (fun h => Slot.t s) (Tropic.fork q6 3 (fun h => 2 * Slot.t s) fun h =>
               Tropic.Op.sub q6 (Slot.t t) (2 * Slot.t s))) }) 1 (Slot.t t) 11 rfl rfl
             have q34 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q17 (Classical.byContradiction q29) q32 (Tropic.Mag.twoMark q6 (Scale.v q3))
             have q36 := fun (q1 : ¬(Scale.Mod q3 (HB.a (Slot.I s)) ∧ Scale.Mod q3 (HB.a (Slot.I s))⁻¹ ∧ Scale.Mod q3 (Slot.t t))) => have q9 := (fun (q4 : Tropic.Cmp q6 (Scale.v q3) (Slot.t t) q7) => have q8 := (@And.intro _ (Scale.Mod q3
               (Slot.t t)) (@And.left _ _ (@And.right _ _ hs)) q4 :); (q1 (And.intro (And.left hs) q8) :) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
               (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q9 q11 _ (Tropic.Mag.plus _ _ _ _ q19 _ q34) (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :)
             exact Classical.byContradiction q36)
  have e : z.tax t = (t.t / s.t)^2 * z.tax s := by
    unfold tax Slot.self Slot.nu Slot.a Slot.b Slot.ell
    rw [i]; field_simp [s.t_pos.ne']
  rw [e]
  have l : t.t / s.t ≤ 2 := (div_le_iff₀ s.t_pos).mpr j
  apply mul_le_mul_of_nonneg_right _ (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          have q4 := Tropic.Op.divRow q3 (Slot.t t * Slot.ell t) (HB.b (Slot.I t))
                                          let q6 := Tropic.Step.zero q3
                                          have q8 := fun (q5 : ¬Tropic.Good q3 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q3 true true (Slot.t t)) (Tropic.Op.ltNot q3 q6 (Slot.t t)) (Slot.t_pos t)
                                            (Tropic.Step.sign_cover _ _ q5)
                                          have q11 := fun (q9 : ¬Tropic.Good q3 true false (HB.ell (Slot.I t))) => @Iff.mp (0 < HB.ell (Slot.I t)) (¬Tropic.Good q3 true true (HB.ell (Slot.I t))) (Tropic.Op.ltNot q3 q6 (HB.ell (Slot.I t)))
                                            (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q9)
                                          have q12 := Tropic.Step.prod_sign q3 (Slot.t t) (HB.ell (Slot.I t)) (Slot.t t * Slot.ell t) rfl false false (Classical.byContradiction q8) (Classical.byContradiction q11)
                                          let q14 := Tropic.Op.inv q3 (HB.b (Slot.I t))
                                          let q16 := Tropic.Op.sub q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                          have q17 := Tropic.Op.subRow q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                          have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q19 := z.K0 + 2
                                          let q20 := Tropic.Op.inv q3 2
                                          let q21 := q19 * Slot.self t
                                          let q22 := (Slot.t t / Slot.t s) ^ 2
                                          let q23 := q22 * tax z s
                                          let q24 : (Tropic.Basis q3) := { base := 27, env := Tropic.fork q3 9 (Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Slot.mu t / Slot.b t) (Slot.nu t)) fun h =>
                                                                             Slot.nu t) (Tropic.fork q3 2 (fun h => Slot.mu t / Slot.b t) (Tropic.fork q3 3 (fun h => q16) fun h => HB.a (Slot.I t)))) (Tropic.fork q3 6 (Tropic.fork q3 5
                                                                             (fun h => HB.b (Slot.I t)) fun h => 2 * Slot.a t) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I t)) (2 * Slot.a t)) (Tropic.fork q3 8 (fun h =>
                                                                             Slot.t t * Slot.nu t / 2) fun h => Slot.t t * Slot.nu t)))) (Tropic.fork q3 14 (Tropic.fork q3 11 (Tropic.fork q3 10 (fun h => Tropic.Op.sub q3
                                            (Slot.t t * Slot.nu t / 2) (Slot.self t)) fun h => Slot.self t) (Tropic.fork q3 12 (fun h => 2) (Tropic.fork q3 13 (fun h => Tropic.Step.one q3) fun h => z.K0))) (Tropic.fork q3 17
                                            (Tropic.fork q3 15 (fun h => q19) (Tropic.fork q3 16 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) z.K0) fun h => q20)) (Tropic.fork q3 18 (fun h => Tropic.Op.sub q3 q21 q23) (Tropic.fork q3 19
                                            (fun h => q23) fun h => q21)))) }
                                          have q25 := Tropic.spot_intro q3 q24 4 (HB.a (Slot.I t)) 27 rfl rfl
                                          have q26 := Tropic.spot_intro q3 q24 5 (HB.b (Slot.I t)) 27 rfl rfl
                                          have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q24 3 q16 27 rfl rfl) _ _ q25 _ _ q26 q17
                                          have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) 2
                                          have q29 := Tropic.spot_intro q3 q24 6 (2 * Slot.a t) 27 rfl rfl
                                          have q30 := Tropic.Op.scaleMul q3 2 (HB.a (Slot.I t)) (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q3 2)
                                          have q31 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q29 _ _ q25 _ _ q30)
                                          have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 7 _ 27 rfl rfl) _ _ q29 _ _ q26 (@Tropic.Op.subRow q3 _ _))
                                          have q33 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q32)
                                          have q34 := Tropic.spot_intro q3 q24 7 (Tropic.Op.sub q3 (HB.b (Slot.I t)) (2 * Slot.a t)) 27 rfl rfl
                                          have q35 := Tropic.Op.leSub q3 (HB.b (Slot.I t)) (2 * Slot.a t)
                                          have q36 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (HB.b (Slot.I t)) (2 * Slot.a t))) q35 (b_le t)
                                          have q39 := Tropic.Op.ltNot q3 (HB.a (Slot.I t)) (HB.b (Slot.I t))
                                          have q41 := fun (q38 : Tropic.Good q3 true true q16) => Iff.mp q39 (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q38)
                                          have q43 := fun (q15 : ¬Tropic.Promo q3 true q16 (HB.b (Slot.I t))) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q34 q36) :);
                                            (Tropic.Lin.finish q3 q24 true q16 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q3 _ 3 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) 2) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 1 (@Tropic.checked q3 q24 _ 27 rfl rfl) q41 :)
                                          have q45 := fun (q13 : ¬Tropic.Good q3 true false q14) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q43) (@Iff.mp _ _ (@Tropic.Step.inv_good q3 _ q14 rfl _ _)
                                            (@Tropic.Step.sign_cover q3 q14 q13))
                                          have q46 := Tropic.Step.prod_sign q3 (Slot.t t * Slot.ell t) q14 (Slot.mu t / Slot.b t) q4 false false q12 (Classical.byContradiction q45)
                                          have q47 := Tropic.spot_intro q3 q24 2 (Slot.mu t / Slot.b t) 27 rfl rfl
                                          have q48 := Tropic.Lin.ofGood _ _ _ (Slot.nu t) false _ _ q47 q46
                                          have q49 := Tropic.spot_intro q3 q24 0 (Tropic.Op.sub q3 (Slot.mu t / Slot.b t) (Slot.nu t)) 27 rfl rfl
                                          have q50 := Tropic.Op.leSub q3 (Slot.mu t / Slot.b t) (Slot.nu t)
                                          have q51 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.mu t / Slot.b t) (Slot.nu t))) q50 (And.left (Slot.nu_bounds t))
                                          have q52 := Tropic.Lin.ofGood _ _ _ (Slot.nu t) _ _ _ q49 q51
                                          have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 2)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q52
                                          have q54 := Tropic.Lin.ofZero _ _ true (Slot.nu t) _ (@Tropic.Lin.radd q3 q24 _ _ q49 _ _ (@Tropic.spot_intro q3 q24 1 _ 27 rfl rfl) _ _ q47 (@Tropic.Op.subRow q3 _ _))
                                          have q56 := Tropic.spot_intro q3 q24 11 (Slot.self t) 27 rfl rfl
                                          have q57 := Tropic.spot_intro q3 q24 8 (Slot.t t * Slot.nu t / 2) 27 rfl rfl
                                          have q58 := Tropic.spot_intro q3 q24 9 (Slot.t t * Slot.nu t) 27 rfl rfl
                                          have q59 := Tropic.Op.flipMul q3 (Slot.t t * Slot.nu t) q20 (Slot.t t * Slot.nu t / 2) (Tropic.Op.divRow q3 (Slot.t t * Slot.nu t) 2)
                                          have q60 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q3 2)
                                          have q61 := Tropic.Lin.rscale _ _ _ _ q57 _ _ q58 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q59 q60)
                                          have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzTimes q3 q24 _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 10 _ 27 rfl rfl) _ _ q56 _ _ q57 (@Tropic.Op.subRow q3 _ _)) 2)
                                          have q65 := Tropic.spot_intro q3 q24 10 (Tropic.Op.sub q3 (Slot.t t * Slot.nu t / 2) (Slot.self t)) 27 rfl rfl
                                          have q66 := Tropic.Op.leSub q3 (Slot.t t * Slot.nu t / 2) (Slot.self t)
                                          have q67 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t t * Slot.nu t / 2) (Slot.self t))) q66 (@And.left _ _ (@Slot.self_bounds t))
                                          have q68 := Tropic.Lin.ofGood _ _ _ (Slot.self t) _ _ _ q65 q67
                                          have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q68 2
                                          have q75 := Tropic.spot_intro q3 q24 18 (Tropic.Op.sub q3 q21 q23) 27 rfl rfl
                                          have q76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q21 q23) e)
                                          have q83 := fun (q81 : Tropic.Good q3 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q3 true true (Slot.t t)) (Tropic.Op.ltNot q3 q6 (Slot.t t)) (Slot.t_pos t)
                                            (Tropic.Step.of_zero q3 (Slot.t t) true q81)
                                          have q86 := fun (q84 : Tropic.Good q3 false false (Tropic.Op.inv q3 (Slot.t s))) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q3 true true (Slot.t s)) (Tropic.Op.ltNot q3 q6 (Slot.t s)) (Slot.t_pos s)
                                            (@Iff.mp _ _ (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.of_zero q3 _ _ q84))
                                          have q87 := Tropic.Step.pow_zero_link q3 (Slot.t t / Slot.t s) q22 1 rfl
                                          have q90 := fun (q80 : Tropic.Good q3 false false q22) => have q88 := (@Iff.mp (Tropic.Good q3 false false q22) (Tropic.Good q3 false false (Slot.t t / Slot.t s)) q87 q80 :);
                                            (Tropic.Step.prod_nz q3 (Slot.t t) (Tropic.Op.inv q3 (Slot.t s)) (Slot.t t / Slot.t s) (Tropic.Op.divRow q3 (Slot.t t) (Slot.t s)) q83 q86 q88 :)
                                          let q92 := q19 * Slot.self s
                                          have q94 := Tropic.Step.pow_even q3 (Slot.t t / Slot.t s) q22 1 rfl
                                          have q101 := Tropic.spot_intro q3 q24 13 (Tropic.Step.one q3) 27 rfl rfl
                                          have q102 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q24 12 2 27 rfl rfl) _ _ q101 _ _ (Tropic.Op.castRow q3 2)
                                          have q103 := Tropic.Lin.rzPlus _ _ _ q102 _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 14 _ 27 rfl rfl) _ _ (Tropic.spot_intro q3 q24 12 2 27 rfl rfl) q19 _
                                            (Tropic.spot_intro q3 q24 15 q19 27 rfl rfl) rfl))
                                          have q104 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.rscale q3 q24 q20 _ (@Tropic.spot_intro q3 q24 17 q20 27 rfl rfl) _ _ q101 2 1 q60)) 3
                                          have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 16 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 q24 14 _ 27 rfl rfl) _ _ q101
                                            (@Tropic.Op.subRow q3 _ _)) _ q104
                                          have q106 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q105)
                                          have q107 := Tropic.spot_intro q3 q24 16 (Tropic.Op.sub q3 (Tropic.Step.one q3) z.K0) 27 rfl rfl
                                          have q108 := @Iff.mp (1 ≤ z.K0) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Tropic.Step.one q3) z.K0)) (@Tropic.Op.leSub q3 _ _) (@And.left _ _ (@Ambient.bound_K0 _))
                                          have q111 := fun (q109 : ¬Tropic.Good q3 true false q20) => Tropic.Op.scalePos _ _ _ _ q60 (Tropic.Step.sign_cover _ _ q109)
                                          have q112 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q3 q24 17 q20 27 rfl rfl) (Classical.byContradiction q111)
                                          have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 17)) q112 6
                                          have q114 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q107 q108) _ q113
                                          have q116 := fun (q100 : ¬Tropic.Good q3 true false q19) => Tropic.Lin.finish q3 q24 true q19 false (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q3 q24 15 q19 27 rfl rfl) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 2)))
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))
                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 17)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 1)))) 3)))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 17)) 6))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q114) 0
                                            (@Tropic.checked q3 q24 _ 27 rfl rfl) q100
                                          have q123 := fun (q1 : ¬0 ≤ tax z s) => have q93 := (fun (q91 : Tropic.Good q3 false false q92) => q1 (Tropic.Step.of_zero q3 q92 false q91) :);
                                            have q95 := (Tropic.Step.prod_sign q3 q22 q92 q23 rfl false true q94 (Tropic.Step.sign_cover q3 q92 q1) :); have q97 := (fun (q79 : Tropic.Good q3 true false q23) =>
                                            Tropic.Step.prod_nz q3 q22 q92 q23 rfl q90 q93 (Tropic.Step.sign_zero _ _ q79 q95) :); have q99 := (fun (q73 : ¬Tropic.Promo q3 false q23 q21) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                            (Tropic.spot_intro q3 q24 20 q21 27 rfl rfl) q73 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 20)) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))
                                            (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q75 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q24 _ q23 _ (@Tropic.Lin.radd q3 q24 _ _
                                            (@Tropic.spot_intro q3 q24 18 _ 27 rfl rfl) q23 _ (Tropic.spot_intro q3 q24 19 q23 27 rfl rfl) q21 _ (@Tropic.spot_intro q3 q24 20 q21 27 rfl rfl) (@Tropic.Op.subRow q3 q21 q23))) _ q77 :);
                                            (Tropic.Lin.finish q3 q24 true q23 false (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.spot_intro q3 q24 19 q23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 27 18))))) q78 0 (@Tropic.checked q3 q24 _ 27 rfl rfl) q97 :) :); have q119 := (fun (q72 : Tropic.Good q3 true false (Slot.self t)) => have q117 := (Tropic.Step.prod_sign q3 q19
                                            (Slot.self t) q21 rfl false false (Classical.byContradiction q116) q72 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q99) q117 :) :); have q121 := (fun
                                            (q55 : Tropic.Good q3 true false (Slot.nu t)) => have q63 := (Tropic.Step.prod_sign q3 (Slot.t t) (Slot.nu t) (Slot.t t * Slot.nu t) rfl false false (Classical.byContradiction q8) q55 :);
                                            have q64 := (Tropic.Lin.ofGood _ _ _ (Slot.self t) false _ _ q58 q63 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q64 _ q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true (Slot.self t) _ q62) _ q70 :); (Tropic.Lin.finish q3 q24 true (Slot.self t) false (Tropic.Pack.spot (Nat.pow 27 11)) q56 (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1))) (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) 2))) q71 1 (@Tropic.checked q3 q24 _ 27 rfl rfl) q119 :) :);
                                            (Tropic.Lin.finish q3 q24 true (Slot.nu t) false (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q53) 0 (@Tropic.checked q3 q24 _ 27 rfl rfl) q121 :)
                                          exact Classical.byContradiction q123))
  exact (pow_le_pow_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q5 := Tropic.Step.zero q3
                               have q7 := fun (q4 : ¬Tropic.Good q3 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q3 true true (Slot.t t)) (Tropic.Op.ltNot q3 q5 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q4)
                               let q9 := Tropic.Op.inv q3 (Slot.t s)
                               have q11 := fun (q8 : ¬Tropic.Good q3 true false q9) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q3 true true (Slot.t s)) (Tropic.Op.ltNot q3 q5 (Slot.t s)) (Slot.t_pos s) (@Iff.mp _ _
                                 (@Tropic.Step.inv_good q3 _ q9 rfl _ _) (@Tropic.Step.sign_cover q3 q9 q8))
                               have q12 := Tropic.Step.prod_sign q3 (Slot.t t) q9 (Slot.t t / Slot.t s) (Tropic.Op.divRow q3 (Slot.t t) (Slot.t s)) false false (Classical.byContradiction q7) (Classical.byContradiction q11)
                               exact Classical.byContradiction (fun (q1 : ¬0 ≤ Slot.t t / Slot.t s) => q1 q12))) l 2).trans (by norm_num)

end Station
end OAI.NumberTheory.RankCircuits.Square
