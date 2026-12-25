-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Merge
public import OAI.NumberTheory.EllipticRank.SAM.Bend
public import OAI.NumberTheory.EllipticRank.SAM.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open scoped Clock
variable {c : Clock G} {P p B : ℝˢ} {I D : NSA.Obj.{0}}

/-- Size of coefficient range: still a power-bounded cost in S, but
large enough to swamp child bound B. -/
structure Enough (c : Clock G) (B : ℝˢ) (n : ℕˢ) : Prop where
  mod : (n:ℝˢ) ≼ₐ[(c.S:ℝˢ)] 1
  large : B ≺ₐ[(c.q:ℝˢ)] n
  seed : Tiny c (HFin n)

set_option maxHeartbeats 4000000 in
theorem Room.enough (r : Room c B) : ∃ n, Enough c B n := by
  obtain ⟨k,m⟩ := r.mod
  rw [abs_one,mul_one,abs_of_pos (show 0 < B by (set_option backward.isDefEq.respectTransparency false in
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) B) (Tropic.fork q4 1 (fun h => B) fun h =>
                                                   Tropic.Step.one q4) }) 1 B 7 rfl rfl
                                                 have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) B) (Tropic.fork q4 1 (fun h => B) fun h => Tropic.Step.one q4) }) 0
                                                   (Tropic.Op.sub q4 (Tropic.Step.one q4) B) 7 rfl rfl
                                                 have q9 := @Iff.mp (1 ≤ B) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Tropic.Step.one q4) B)) (Tropic.Op.leSub q4 (Tropic.Step.one q4) B) (low r)
                                                 have q10 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q8 q9
                                                 have q12 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q4) _ (@Tropic.Lin.radd q4 _ _ _ q8 B _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ B))
                                                 have q14 := fun (q1 : ¬0 < B) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true B) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ B) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _
                                                   (Tropic.Step.one q4) _ _ _ q6 (Classical.byContradiction q5) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 7 0))) q10 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q11) 0
                                                                                                (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                 exact Classical.byContradiction q14)), abs_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                        let q2 : (Hy ℝ) := hnatCast (Clock.S c)
                                                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                        let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                        have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) q2 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _
                                                                                                          (@Clock.S_trigger G c))
                                                                                                        have q8 := fun (q5 : Tropic.Good q4 true true q2) => have q6 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast (Clock.S c)) q5 :);
                                                                                                          (Tropic.Step.cmp_z _ _ _ _ q7 q6 :)
                                                                                                        have q9 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) q8
                                                                                                        exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q9))),max_eq_right (by 
                                                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 : (Hy ℝ) := hnatCast (Clock.S c)
                                                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                      let q6 := Tropic.Step.one q5
                                                                                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                                                      let q10 := Tropic.Op.sub q5 2 q2
                                                                                                      let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2
                                                                                                        (fun h => 2) fun h => q10) }
                                                                                                      have q12 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q11 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl) _ _
                                                                                                        (Tropic.Op.castRow q5 2)
                                                                                                      have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q5 q11 2 2 11 rfl rfl) (Tropic.Op.subRow q5 2 q2)
                                                                                                      have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                                                      have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) q2 q6) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                                                                                      have q26 := fun (q23 : Tropic.Good q5 true true q2) => have q24 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Clock.S c)) q23 :);
                                                                                                        (Tropic.Step.cmp_z _ _ _ _ q25 q24 :)
                                                                                                      have q30 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 1))))) 11 rfl rfl
                                                                                                      have q32 := fun (q1 : ¬2 ≤ q2) => have q19 := (fun (q17 : ¬Tropic.Good q5 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
                                                                                                        (@Tropic.Step.sign_cover q5 q10 q17)) :); have q20 := (Tropic.Lin.ofGood q5 q11 true q2 false q10 (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                                        (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl) (Classical.byContradiction q19) :); have q28 := (fun (q9 : ¬Tropic.Cmp q5
                                                                                                        (Tropic.Step.two q5) q2 q6) => have q15 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl) q9 :);
                                                                                                        have q16 := (Tropic.Lin.times q5 q11 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q15 2 :);
                                                                                                        have q21 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) q16
                                                                                                        (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q14) _ q21 :);
                                                                                                        (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot (Nat.pow 11 3)))) q22 0
                                                                                                        (@Tropic.checked q5 q11 _ 11 rfl rfl) q26 :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q5
                                                                                                        (hnatCast (Clock.q c))) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) q25 q8 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                                                                                                      exact Classical.byContradiction q32))] at m
  refine ⟨c.S^(k+1),⟨by rw [hnatCast_pow]; exact pow_mod _ _,?_,?_⟩⟩
  · rw [hnatCast_pow,pow_succ]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Clock.q c)
     let q3 : (Hy ℝ) := hnatCast (Clock.S c)
     let q4 := q3 ^ k
     let q5 := q4 * q3
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
     let q13 := Tropic.Op.sub q8 B q4
     let q14 := Tropic.Op.sub q8 q9 B
     let q15 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q3) fun h => q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q5) fun h => B) (Tropic.fork q8 5
       (fun h => q13) fun h => q14)) }
     have q17 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 B q4) m
     have q18 := Tropic.Lin.ofGood _ _ _ B _ _ _ (Tropic.spot_intro q8 q15 5 q13 11 rfl rfl) q17
     have q23 := @Iff.mp (1 ≤ B) (Tropic.Good q8 true true q14) (Tropic.Op.leSub q8 q9 B) (low r)
     have q24 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q15 6 q14 11 rfl rfl) q23
     have q28 := fun (q21 : ¬Tropic.Promo q8 true q9 B) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 4 B 11 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q15 _ q9 _ (@Tropic.Lin.radd q8 q15 q14 _
       (@Tropic.spot_intro q8 q15 6 q14 11 rfl rfl) B _ (@Tropic.spot_intro q8 q15 4 B 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) (@Tropic.Op.subRow q8 q9 B))) _ q25 :);
       (Tropic.Lin.finish q8 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
          (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) q26 0
          (@Tropic.checked q8 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q8) :)
     have q29 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q28)
     have q31 := fun (q12 : ¬Tropic.Promo q8 true B q4) => have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q4 11 rfl rfl) q12 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ B _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 5 _ 11 rfl rfl) q4 _
       (@Tropic.spot_intro q8 _ 2 q4 11 rfl rfl) B _ (@Tropic.spot_intro q8 _ 4 B 11 rfl rfl) (@Tropic.Op.subRow q8 B q4))) _ q19 :);
       (Tropic.Lin.finish q8 q15 true B true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q8 _ 4 B 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q20 0
          (@Tropic.checked q8 q15 _ 11 rfl rfl) q29 :)
     have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
     have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
     let q34 := Tropic.Step.two q8
     have q35 := Tropic.Step.cmp_link _ q34 _ _ q32 (Tropic.Step.cmp_link _ q34 _ _ q33 q11)
     have q36 := @Iff.mp _ (¬Tropic.Cmp q8 q2 q3 q9) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
     have q37 := Tropic.Step.prod_nz q8 q4 q3 q5 rfl q35 (Tropic.Step.cmp_z _ _ _ _ q36)
     have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q15 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q5 11 rfl rfl) (@Eq.refl (Hy ℝ) q5) q37
     have q39 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q38)
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q2 _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 11 rfl rfl))) _ q39
     have q44 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q15 4 B 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q4 11 rfl rfl) q32 (Tropic.Step.cmp_link _ q34 _ _ q33 q11) (Tropic.Mag.twoMark q8 q2)
     have q46 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
     have q48 := fun (q1 : ¬Much q2 B q5) => have q42 := (fun (q41 : ¬Tropic.Cmp q8 q2 q5 B) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 3 q5 11 rfl rfl) _ _
       (Tropic.spot_intro q8 q15 4 B 11 rfl rfl) (Classical.byContradiction q42) q37 (Tropic.Mag.rootMark q8 q2) :); have q45 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) :);
       have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q3 11 rfl rfl) q36 q11 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
     exact Classical.byContradiction q48)
  · let d : ℕˢ := c.t * ((k:ℕˢ)+1)
    rw [show c.S^(k+1) = 2^d by
      unfold d
      change (2^c.t : ℕˢ)^(k+1) = _
      (suffices q0 : ∀ (capture : ℕ), @Eq ℕ ((Nat.cast (nat_lit 2) ^ capture) ^ (k + OfNat.ofNat (nat_lit 1))) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@HMul.hMul ℕ ℕ ℕ _ capture (@HAdd.hAdd ℕ ℕ ℕ _ (Nat.cast k) (@OfNat.ofNat ℕ
         (nat_lit 1) One.toOfNat1)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q5 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (k + 1) ((2 ^ Clock.t c : (NSA.Obj.El (fixed ℕ))) :)
          let q8 : (NSA.Obj.El (fixed ℕ)) := Nat.cast k + 1
          have q9 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (Clock.t c * q8)
          have q21 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
            have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (Nat.cast k) 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) (@Transfer.tr_std q1 ℕ _)) :); have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.t c) q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (Clock.t c)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ Clock.t c : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q6 :);
            have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i =>
            Nat.cast k + 1) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (Clock.t c) q8) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c * q8) _ (fun i =>
            q2 i * (Nat.cast k + 1)) q10 q14 :); have q16 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q7) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q15) :); have q18 := (Transfer.finish _ _ q16 (fun
            (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
          exact Transfer.doneClose _ _ q21); intro capture); simp [pow_mul]]
    refine ⟨d,Bits.fin d,?_⟩
    unfold d; (set_option backward.isDefEq.respectTransparency false in
               let q2 : (NSA.Obj.El (fixed ℕ)) := Nat.cast k + 1
               let q3 : (Hy ℝ) := hnatCast (Clock.t c * q2)
               let q4 : (Hy ℝ) := hnatCast (Clock.q c)
               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
               let q8 := Tropic.Step.two q7
               have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q10 := Tropic.Step.one q7
               have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
               let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q15 := Tropic.X.NF.scale q7 q10 2 q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q13
               have q18 := fun (q5 : ¬Tropic.Cmp q7 q8 2 q10) => have q11 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q7) q5 :); have q16 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q15 :);
                 (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q16) :)
               have q21 := fun (q19 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q19)
               have q22 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21
               let q23 : (Hy ℝ) := hnatCast c.L
               have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q23 q10) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
               let q25 : (Hy ℝ) := hnatCast (Clock.t c)
               let q26 : (Hy ℝ) := hnatCast q2
               let q27 := q25 * q26
               let q28 : (Hy ℝ) := hnatCast c.g
               let q29 := q23 * q28
               let q30 := Tropic.Op.mul q7 q28 q28
               let q31 : (Tropic.Basis q7) := { base := 43, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q23) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q23) (Tropic.fork q7 3 (fun h => q4)
                                                  fun h => q25))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q26) (Tropic.fork q7 6 (fun h => q27) fun h => q3)) (Tropic.fork q7 8 (fun h => q28) (Tropic.fork q7 9 (fun h => q29) fun h =>
                 q30))) }
               have q32 := Tropic.spot_intro q7 q31 2 (Tropic.Step.cost q7 q23) 43 rfl rfl
               let q33 := Tropic.Mag.join q7 q8 q23
               have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q33)
               have q35 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 1 q23 43 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q24) q34
               have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 43 rfl rfl) (@Tropic.Mag.rightMark q7 _ q8 _ (@Tropic.Mag.rootMark q7 _))) _ q35
               have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 43 rfl rfl))) _ q36
               have q38 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))) 43 rfl rfl
               have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 1 q23 43 rfl rfl) q24 q22 _ q37 q38
               let q41 : (Hy ℝ) := hnatCast (Nat.cast k)
               have q42 := Tropic.Op.aliasEq q7 q41 (Nat.cast k) (Cash.NSARules.nat_natCast k)
               have q43 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Nat.cast k) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
               have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
               let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Nat.cast k) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
               have q46 := Tropic.X.NF.scale q7 (Nat.cast k) q41 q45 q45 0 1 0 0 rfl q42 (Tropic.X.NF.atom q7 (Nat.cast k)) q44
               let q47 : (Hy ℝ) := hnatCast 1
               have q48 := Tropic.Op.aliasEq q7 q47 q10 Cash.NSARules.nat_one
               have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
               have q50 := Tropic.X.NF.scale q7 q10 q47 q14 q14 0 1 0 0 rfl q48 (Tropic.X.NF.one q7) q49
               have q51 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q45 q14
               let q52 := q41 + q47
               let q53 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q14 q45
               have q54 := Tropic.X.NF.add q7 q41 q47 q52 q45 q14 q53 rfl q46 q50 q51
               have q55 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q14 q45
               have q56 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q49 q44 q55
               have q57 := Tropic.X.NF.scale q7 q52 q26 q53 q53 0 1 0 0 rfl (@Tropic.Op.aliasEq q7 q26 _ (@Cash.NSARules.nat_add _ _)) q54 q56
               let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q59 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q58
               have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
               have q61 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q25 _ _ _ 1 q43
               have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
               let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q58
               let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Nat.cast k) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
               let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64
               have q66 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q63 q65
               have q67 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q60 q62 q66
               let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q65 q63
               have q69 := Tropic.X.NF.mul q7 q25 q26 q27 q63 q53 q68 (@Eq.refl (Hy ℝ) q27) (Tropic.X.NF.atom q7 q25) q57 q67
               have q70 := Tropic.Step.prod_sign q7 q25 q26 q27 rfl false false (Cash.NSARules.nat_nonneg (Clock.t c)) (trop_hnatCast q2)
               have q71 := Tropic.Op.aliasEq q7 q3 q27 (Cash.NSARules.nat_mul (Clock.t c) q2)
               have q72 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q64
               have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
               have q74 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q58
               have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
               have q76 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q65 q63
               have q77 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q7) q65 q63 q14 q65 q63 q68 q73 q75 q76
               have q78 := Tropic.X.NF.scale q7 q27 q3 q68 q68 0 1 0 0 (@Eq.refl Bool true) q71 q69 q77
               have q79 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good q7 true q3 false q27 q68 q69 q70) q78
               have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q83 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
               let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q64
               have q85 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q65 q63 q84 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q58) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
                 (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q81 q82 q83
               have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q89 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q84 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q58) q65 q63 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
                 (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q87 q88 q83
               have q99 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q4 q10) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
               have q101 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q28 q10) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
               have q102 := Tropic.Step.prod_nz q7 q23 q28 q29 rfl (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Step.cmp_z _ _ _ _ q101)
               have q103 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q31 1 q23 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 8 q28 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 q29 43 rfl rfl) rfl q102
               have q104 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q103) 2
               have q105 := Tropic.Mag.strong _ _ q33 _ _ _ (Tropic.spot_intro q7 q31 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 1 q23 43 rfl rfl) q24 q22
               have q106 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q33)
               have q107 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q32 q106) 3
               have q108 := Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q105 _ q107)
               have q110 := Tropic.X.G.multiple _ _ _ _ _ (Tropic.X.G.nat q7 XRTrop.arch k) q42
               have q111 := Tropic.X.G.multiple _ _ q10 _ _ (Tropic.X.G.one q7 XRTrop.arch) q48
               have q112 := Tropic.Op.aliasEq q7 q26 q52 (Cash.NSARules.nat_add (Nat.cast k) 1)
               have q113 := Tropic.X.G.multiple q7 XRTrop.arch q52 q26 1 (Tropic.X.G.add _ _ _ _ _ q110 q111 rfl) q112
               have q115 := Tropic.Step.prod_nz q7 q28 q28 q30 rfl (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Step.cmp_z _ _ _ _ q101)
               have q116 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q31 8 q28 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 8 q28 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 10 q30 43 rfl rfl) (@Eq.refl (Hy ℝ) q30) q115
               have q117 := Tropic.Mag.negUnit q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) q116
               let q126 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q127 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q126
               have q128 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q23 _ _ _ 1 q127
               have q129 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
               let q130 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 1) q126
               let q131 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q130
               have q132 := Tropic.X.NF.mul q7 q23 q28 q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q126) q131 (@Eq.refl (Hy ℝ) q29) (Tropic.X.NF.atom q7 q23) (Tropic.X.NF.atom q7 q28) q129
               have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q135 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q130
               have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q63
               have q139 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q135 q63 q131 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q63 q137 q138
               have q140 := Tropic.X.NF.sub q7 q25 q29 (Tropic.Op.sub q7 q25 q29) q63 q131 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q135 q63) (Tropic.Op.subRow q7 q25 q29) (Tropic.X.NF.atom q7 q25) q132 q139
               have q141 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q25 q29) (@Clock.t_trigger G c))
               have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q137 q82 q83
               have q143 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q140 q141) q142
               have q144 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q58)
               have q145 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q137 q144
               have q153 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q25 q29) (@Clock.t_trigger G c))
               have q155 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q135 q84
               have q156 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q84
               have q157 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q84 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q58) q63 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q84 q88 q156
               have q158 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q157 q155
               have q160 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q126
               have q161 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q23 _ _ _ 1 q160
               have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q161 rfl
               have q163 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q28 _ _ _ 1 1 q12
               have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
               let q165 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q135 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q165)
               have q167 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q162 q164 q166
               let q168 := Tropic.Op.sub q7 q28 q23
               let q169 := Tropic.Op.mul q7 q28 q168
               have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q171 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q126)
               have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q170 q171
               have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q28 q23) (Tropic.X.NF.atom q7 q28) (Tropic.X.NF.atom q7 q23) q172
               have q174 := Tropic.X.NF.mul _ q28 _ q169 _ _ _ (@Eq.refl (Hy ℝ) q169) (Tropic.X.NF.atom q7 q28) q173 q167
               have q175 := @Iff.mp _ (Tropic.Good q7 true true q168) (Tropic.Op.leSub q7 q28 q23) (@And.right _ _ (@Clock.g_trigger G c))
               have q176 := Tropic.Step.prod_sign q7 q28 q168 q169 (@Eq.refl (Hy ℝ) q169) false true (Cash.NSARules.nat_nonneg c.g) q175
               have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q137 q177 q83
               have q179 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q30 true _ _ q174 q176) q178
               let q180 := Tropic.Op.mul q7 q25 (Nat.cast k)
               have q181 := Tropic.X.NF.mul _ q25 _ q180 _ _ _ rfl (Tropic.X.NF.atom q7 q25) (Tropic.X.NF.atom q7 (Nat.cast k)) q62
               have q182 := @Cash.Rules.natNonneg (Hy ℝ) (Tropic.X.NF.setup q7) k
               have q183 := Tropic.Step.prod_sign q7 q25 (Nat.cast k) q180 rfl false false (Cash.NSARules.nat_nonneg (Clock.t c)) q182
               let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q165
               have q185 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q65 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q131 q184)
               have q186 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q30 false _ _ q181 q183) q179 q185
               have q187 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q184
               have q188 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q131 q184 q135 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q184 q137 q187
               have q189 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q184
               have q190 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q135 q84 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q131 q184) q65 q184 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q184 q188 q87 q189
               have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q195 := fun (q152 : ¬Tropic.Cmp q7 q8 q30 q27) => have q154 := (Tropic.X.D.small q7 true q30 true q27 q68 q69 q152 :); have q159 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q154 q85)
                 (Tropic.X.D.good _ _ q30 _ _ _ q140 q153) q158 :); have q192 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q159 q186 q190) (@Tropic.X.NF.mul q7 q28 q28 q30 _ _ _ (@Eq.refl (Hy ℝ) q30)
                 (Tropic.X.NF.atom q7 q28) (Tropic.X.NF.atom q7 q28) q164) q191 :); have q193 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q7 q28 q30 rfl) q192 :);
                 (Tropic.Step.prod_nz _ q28 q28 _ (@Eq.refl (Hy ℝ) q30) (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Step.cmp_z _ _ _ _ q101) q193 :)
               have q196 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 10 q30 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q27 43 rfl rfl) (Classical.byContradiction q195) q115 q34
               have q201 := fun (q1 : ¬Grow 2 q3 q4) => have q91 := (fun (q40 : Tropic.Good q7 false false q25) => have q80 := (Tropic.Step.prod_sign q7 q25 q26 q27 rfl true false (Tropic.Step.of_zero q7 q25 true q40) (trop_hnatCast q2) :);
                 have q86 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q7 true q3 true q27 q68 q69 q80) q85 :); have q90 := (Tropic.Step.sign_zero _ _ q79 (Tropic.X.D.doneNeg _ _ _ _ _ q86 q78 q89) :);
                 (Tropic.Step.cmp_z q7 q8 q3 q4 q1 q90 :) :); have q96 := (fun (q92 : Tropic.Good q7 false false q26) => have q93 := (Tropic.Step.prod_sign q7 q25 q26 q27 rfl false true (Cash.NSARules.nat_nonneg (Clock.t c))
                 (Tropic.Step.of_zero q7 q26 true q92) :); have q94 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q7 true q3 true q27 q68 q69 q93) q85 :); have q95 := (Tropic.Step.sign_zero _ _ q79
                 (Tropic.X.D.doneNeg _ _ _ _ _ q94 q78 q89) :); (Tropic.Step.cmp_z q7 q8 q3 q4 q1 q95 :) :); have q97 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q31 4 q25 43 rfl rfl) _ _
                 (Tropic.spot_intro q7 q31 5 q26 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q27 43 rfl rfl) (@Eq.refl (Hy ℝ) q27) (Tropic.Step.prod_nz q7 q25 q26 q27 rfl q91 q96) :); have q98 := (Tropic.Mag.times _ _ _ _
                 (Tropic.Mag.ofUnit _ _ q33 _ q97) 2 :); have q100 := (Tropic.Mag.strong q7 q31 q33 q8 q4 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q7 q31 3 q4 43 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 43 7))
                 (Tropic.spot_intro q7 q31 7 q3 43 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q99) :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q100) _ q108 :); have q114 := (Tropic.Mag.weak _ _ _ q8 _ _
                 (Tropic.spot_intro q7 q31 5 q26 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q10 43 rfl rfl) (Tropic.X.G.upper _ _ _ q113 rfl) q96 q34 :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q114 2) _
                 (Tropic.Mag.ofUnit _ _ q33 _ q117) :); have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q33 _ q35 3) _ q118 :); have q123 := (fun (q120 : ¬Tropic.Cmp q7 q8 q3 q27) =>
                 have q121 := (Tropic.X.D.small q7 false q3 false q27 q68 q69 q120 :); (Tropic.Step.cmp_z q7 q8 q3 q4 q1 (Tropic.X.D.donePos _ _ _ _ q121 q78) :) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro q7 q31 7 q3 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q27 43 rfl rfl) (Classical.byContradiction q123) (Tropic.Step.cmp_z q7 q8 q3 q4 q1) q34 :); have q150 := (fun (q125 : ¬Tropic.Cmp q7 q8 q25 q29) =>
                 have q133 := (Tropic.X.D.small q7 true q25 true q29 q131 q132 q125 :); have q136 := (Tropic.X.D.negate q7 true q25 q131 q135 q133 q134 :); have q146 := (Tropic.X.D.doneNeg _ _ _ _ _
                 (Tropic.X.D.plus _ _ _ _ _ _ q136 q143 q145) (Tropic.X.NF.atom q7 q25) q88 :); have q147 := (Tropic.Step.prod_sign q7 q25 q26 q27 rfl true false q146 (trop_hnatCast q2) :); have q148 := (Tropic.X.D.negate _ _ _ _ _
                 (Tropic.X.D.good q7 true q3 true q27 q68 q69 q147) q85 :); have q149 := (Tropic.Step.sign_zero _ _ q79 (Tropic.X.D.doneNeg _ _ _ _ _ q148 q78 q89) :); (Tropic.Step.cmp_z q7 q8 q3 q4 q1 q149 :) :);
                 have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 4 q25 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 q29 43 rfl rfl) (Classical.byContradiction q150) q91 q34 :); have q197 := (Tropic.Mag.plus _ _ _ _
                 (Tropic.Mag.times _ _ _ _ q151 2) _ q196 :); have q198 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q124 _ q197) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro q7 q31 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q31 3 q4 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q22 _ (Tropic.Mag.plus _ _ _ _ q109 _ q198)
                 (@Tropic.checked q7 q31 _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q199) :)
               exact Classical.byContradiction q201)

variable {n : ℕˢ}

theorem Enough.small (e : Enough c B n) : G.Small (HFin n) :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.one q3
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.q c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                        have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h => hnatCast n) }) 1
                          (Scale.v G) 7 rfl rfl
                        have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h => hnatCast n) }) 2
                          (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                        have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.S c)) (Scale.v G))
                        have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q8 _ _ q9 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q10
                        have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q11
                        have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q12
                        have q14 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                          hnatCast n) }) 0 q4 7 rfl rfl
                        have q15 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.S c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                        have q16 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h => hnatCast n) })
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                        have q18 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h => hnatCast n) }) 3
                          (hnatCast n) 7 rfl rfl
                        have q19 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.S c)) (Scale.v G))
                        have q21 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h => hnatCast n) })
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 7 3))))) 7 rfl rfl
                        have q24 := fun (q1 : ¬Scale.Mod G (hnatCast n)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast n) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (hnatCast (Clock.S c)) (hnatCast n) q4 (mod e) q5 :);
                          have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q15 q6 _ q13 q16 :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q14 (mod e) q5 (Tropic.Mag.leftMark _ _ _ _ q19) :);
                          have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q18 q1 q6 _ q20 q21 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q22) :)
                        exact Classical.byContradiction q24))

theorem Enough.slim (e : Enough c B n) : Slim c (Coeff c n) :=
  e.seed.deck (by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q3 : (Hy ℝ) := hnatCast (Clock.q c)
                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                   let q7 := Tropic.Step.two q6
                   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                   have q10 := fun (q4 : (Tropic.Good q6 false false (q3 ^ 4) :)) => have q9 := (@Iff.mp (Tropic.Good q6 false false (q3 ^ 4) :) (Tropic.Good q6 false false q3) (Tropic.Step.pow_zero_link q6 q3 (q3 ^ 4 :) 3 rfl) q4 :);
                     (Tropic.Step.cmp_z _ _ _ _ q8 q9 :)
                   have q11 := Tropic.spot_intro q6 (({ base := 17, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 ^ 4) fun h => q3 * q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) fun h => q3) } : (Tropic.Basis q6)) :) 2
                     (Tropic.Step.one q6) 17 rfl rfl
                   have q12 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q11)
                   have q13 := Tropic.Step.prod_nz q6 q3 q3 (q3 * q3) rfl (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Step.cmp_z _ _ _ _ q8)
                   have q14 := Tropic.spot_intro q6 (({ base := 17, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 ^ 4) fun h => q3 * q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) fun h =>
                     q3) } : (Tropic.Basis q6)) :) 3 q3 17 rfl rfl
                   have q15 := Tropic.spot_intro q6 (({ base := 17, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 ^ 4) fun h => q3 * q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) fun h => q3) } : (Tropic.Basis q6)) :) 1
                     (q3 * q3) 17 rfl rfl
                   have q16 := Tropic.Mag.ofMul _ _ _ _ q14 _ _ q14 _ _ q15 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q3 * q3)) q13
                   have q17 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q12 2) _ (Tropic.Mag.ofUnit _ _ q7 _ q16)
                   have q18 := Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofPow q6 _ q3 _ q14 _ _ (@Tropic.spot_intro q6 _ 0 _ 17 rfl rfl) 4 rfl (Tropic.Step.cmp_z _ _ _ _ q8)))
                   have q21 := fun (q19 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
                   have q22 := Tropic.Mag.strong _ _ q7 _ _ _ q11 _ _ q14 q8 q21
                   have q23 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.times _ _ _ _ q22 2)
                   have q24 := Tropic.spot_intro q6 (({ base := 17, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 ^ 4) fun h => q3 * q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) fun h => q3) } : (Tropic.Basis q6)) :) 0
                     (q3 ^ 4 :) 17 rfl rfl
                   have q25 := Tropic.checked q6 (({ base := 17, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 ^ 4) fun h => q3 * q3) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6) fun h => q3) } : (Tropic.Basis q6)) :)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 17 2)))) 2)))) 17 rfl rfl
                   have q27 := fun (q1 : (¬Grow 2 (q3 * q3) (q3 ^ 4) :)) => have q26 := (Tropic.Mag.forceOut _ _ _ q7 _ _ q24 _ _ q15 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q17 _ q23) q25 :); (Tropic.Mag.finish _ _ q26 :)
                   exact Classical.byContradiction q27))

variable {X Z : C.Obj} {r : Rig I D c X Z} {h : G.R}
open Flag

theorem fee_cap (L : r.Laser P p h) (room : Room c B) (w : Ray I)
    (pose : Pose c P B w) {F : X.Flag} (hf : F.Within 0 1) :
    r.fee w F ≤ 2 * G.res B * G.res P := by
  have sq : (F.norm * (r.warm w).norm)^2 ≤ (G.res B * G.res P)^2 := by
    rw [mul_pow]
    apply (mul_le_mul ((norm_unit hf).trans L.dim_x)
      (L.warm_norm room pose) (sq_nonneg _) ((sq_nonneg _).trans
        ((norm_unit hf).trans L.dim_x))).trans
    exact le_of_eq (by ring)
  have a := abs_le.mp (pair_CS F (r.warm w))
  have b := abs_le.mp (pair_CS F (r.cold w))
  rw [←(r.axis _).norm_eq] at b
  have nn : 0 ≤ G.res B * G.res P :=
    mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Step.one q4
                    let q6 := B - Scale.R.val (Scale.res G B)
                    let q7 := Tropic.Op.sub q4 q5 B
                    let q8 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q7) (Tropic.fork q4 3 (fun h => B) fun h => Scale.R.val (Scale.res G B))) }
                    have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 2 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 B 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) (Tropic.Op.subRow q4 q5 B)
                    have q10 := Tropic.spot_intro q4 q8 4 (Scale.R.val (Scale.res G B)) 11 rfl rfl
                    have q11 := Tropic.Op.subRow q4 B (Scale.R.val (Scale.res G B))
                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q6 11 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q4 q8 3 B 11 rfl rfl) q11
                    have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q12)
                    have q18 := @Iff.mp (1 ≤ B) (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 B) (Room.low room)
                    have q19 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q8 2 q7 11 rfl rfl) q18
                    have q25 := Tropic.Op.impApp _ _ (@Scale.res_approx G B) (Room.modG room)
                    have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q6) (@Iff.refl _) q25
                    let q27 := Tropic.Step.two q4
                    have q30 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                    have q32 := fun (q1 : ¬0 ≤ Scale.res G B) => have q15 := (fun (q14 : Tropic.Good q4 true false (Scale.R.val (Scale.res G B))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q14) :);
                      have q16 := (Tropic.Lin.ofGood q4 q8 true q5 true (Scale.R.val (Scale.res G B)) (Tropic.Pack.spot (Nat.pow 11 4)) q10 (Tropic.Step.sign_cover _ _ q15) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 11 4))) q16 :); have q23 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) => have q20 := (Tropic.Lin.ofNotPromo q4 q8 q5 true q6 (Tropic.Pack.spot (Nat.pow 11 0))
                      (Tropic.spot_intro q4 q8 0 q6 11 rfl rfl) q2 :); have q21 := (Tropic.Lin.plus q4 q8 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q20 :);
                      (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                      (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0 (@Tropic.checked q4 q8 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _
                      (Classical.byContradiction q23) :); have q28 := (Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q29 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) _ _
                      (Tropic.spot_intro q4 q8 0 q6 11 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q8 0 q6 11 rfl rfl) _ _
                      (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) q26 q28 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                    exact Classical.byContradiction q32)) (X.dim_nonneg.trans L.dim_x)
  rw [Rig.fee,width]
  linarith only [a,b,le_of_sq_le_sq sq nn]

set_option maxHeartbeats 4000000 in
private theorem temper_tick (v : OK c P) (L : r.Laser P p h) (room : Room c B)
    (e : Enough c B n)
    [G.Small (HFin n)] [Nonempty (HFin n)]
    (W : Rays c I) (pose : ∀ i, Pose c P B (W i)) (b : Coeff c n) (i : HFin c.q)
    {F : X.Flag} (hf : F.Within 0 1) :
    ravg (fun t : HFin n => r.fee (W i)
      (r.spin (testRay W b i (hval t+1)) F)) ≤ₐ[c.d] 0 := by

  have pS : 0 ≤ (c.S:ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hnatCast (Clock.S c)))) => q1 (trop_hnatCast (Clock.S c))
                                exact Classical.byContradiction q2)
  have mS : G.Mod c.S := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Hy ℝ) := hnatCast (Clock.S c)
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                             let q10 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v G) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v G)) (Tropic.fork q5 3 (fun h =>
                               q2) fun h => Tropic.Step.cost q5 q2)) }
                             have q11 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 (Scale.v G)) 7 rfl rfl
                             have q12 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 (Scale.v G))
                             let q13 := Tropic.Step.two q5
                             have q14 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q10 1 (Scale.v G) 7 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q9) q12
                             have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _))) _ q14
                             have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q15
                             have q17 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                             have q18 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                             have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 (Scale.v G) 7 rfl rfl) q17 q8 _ q16 q18
                             have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) q2 q6) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                             have q21 := Tropic.spot_intro q5 q10 4 (Tropic.Step.cost q5 q2) 7 rfl rfl
                             have q22 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q10 3 q2 7 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q20) q12
                             have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q10 _ q2 _ (@Tropic.spot_intro q5 q10 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _))) _ q22
                             have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q10 _ _ (@Tropic.Mag.ofOne q5 q10 _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl))) _ q23
                             have q27 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q2 7 rfl rfl) q1 q8 _ q24
                               (@Tropic.checked q5 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q25) :)
                             exact Classical.byContradiction q27)
  have r1 := room.bigger e.mod
  have k := bend F (n:=n)
    (fun t a => unit c * r.read (testRay W b i t) a)
    (fun t => r.warm (testRay W b i t)) (fun t => r.cold (testRay W b i t))
    (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Rig.legal_warm r J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
      ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
      Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
      ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c))
      (fixed ℕ)) (hval i)) J) a) (legal_auto (charge b) J)))) (legal_auto W J)))) (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Rig.legal_cold r J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
      ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
      Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
      ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
         (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (fixed ℕ)) (hval i)) J) a) (legal_auto (charge b) J)))) (legal_auto W J))))
    (fun _ l => L.warm r1 (test_pose pose _ _ l))
    (fun _ l => (L.cold r1 (test_pose pose _ _ l)).congr (by simp))
    ((L.warm room (pose i)).scale pS mS)
    (((L.cold room (pose i)).scale pS mS).congr (by simp))
    (fun t _ a => by simp only [Rig.read_eq,test_succ,hnatCast_add,hnatCast_mul]; ring)
  simp only [width_scale pS] at k
  rw [ravg_mul _ (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_width J) (legal_auto X J)) (legal_auto (Rig.warm r (ieval W i)) J)) (legal_auto (Rig.cold r (ieval W i)) J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_ringBack J) (legal_auto X J)) (Plot.app (Rig.legal_warm r J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
    ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
    Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c))
    (fixed ℕ)) (hval i)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) a))) (legal_auto 1 J)))) (legal_auto (charge b) J)))) (legal_auto W J))))) (Plot.app (Rig.legal_cold r J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
    ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
    Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))
    (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
       (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c))
      (fixed ℕ)) (hval i)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) a))) (legal_auto 1 J)))) (legal_auto (charge b) J)))) (legal_auto W J))))) (legal_auto F J))),mul_div_assoc] at k
  have q : r.fee (W i) F / G.res n ≺ₐ[c.d] 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast n
     let q3 := Rig.fee r (ieval W i) F / Scale.res G q2
     let q4 : (Hy ℝ) := hnatCast (Clock.q c)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Iff.mp _ (¬Tropic.Cmp q7 q4 q2 B) (@Iff.refl _) (Enough.large e)
     have q10 := Tropic.Step.cmp_link q7 (hnatCast (Clock.S c)) q2 q8 (Enough.mod e) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q11 := Scale.R.val (Scale.res G q4)
     let q12 := q4 - q11
     let q13 := Tropic.Step.cost q7 q11
     let q14 := Scale.R.val (Scale.res G q2)
     let q15 := Scale.R.val (Rig.fee r (ieval W i) F)
     let q16 := q15 / q14
     let q17 := Scale.R.val (Scale.res G P)
     have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q19 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Scale.res G B))
     let q20 := Scale.R.val (2 * Scale.res G B) * q17
     let q21 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q12) (Tropic.fork q7 1 (fun h => q8) fun h => q4)) (Tropic.fork q7 3 (fun h => Scale.v G)
                                        (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Scale.v G)) fun h => Tropic.Step.cost q7 q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => B) (Tropic.fork q7 7 (fun h => q2) fun h =>
                                        Tropic.Op.sub q7 q8 B)) (Tropic.fork q7 9 (fun h => q11) (Tropic.fork q7 10 (fun h => q13) fun h => q14)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => Tropic.Op.inv q7 q14)
       (Tropic.fork q7 13 (fun h => q15) fun h => q16)) (Tropic.fork q7 15 (fun h => q17) (Tropic.fork q7 16 (fun h => q19) fun h => q20))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => 2) (Tropic.fork q7 19 (fun h =>
       Tropic.Op.sub q7 2 q17) fun h => Tropic.Op.sub q7 q15 q20)) (Tropic.fork q7 21 (fun h => q2 - q14) (Tropic.fork q7 22 (fun h => Scale.R.val (Scale.res G B)) fun h => B - Scale.R.val (Scale.res G B))))) }
     have q22 := Tropic.spot_intro q7 q21 4 (Tropic.Step.cost q7 (Scale.v G)) 21 rfl rfl
     have q23 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (hnatCast (Clock.S c)) (Scale.v G)) q4)
     have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
     have q25 := Tropic.spot_intro q7 q21 3 (Scale.v G) 21 rfl rfl
     have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
     let q27 := Tropic.Step.two q7
     have q28 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (hnatCast (Clock.S c)) (Scale.v G)) q4)
     have q29 := Tropic.Mag.weak _ _ _ q27 _ _ q25 _ _ q22 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q26) q28
     have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q24) _ q29
     have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 21 rfl rfl))) _ q30
     have q32 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast (Clock.S c)) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
     have q33 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
     have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ q25 q32 q10 _ q31 q33
     have q35 := Tropic.spot_intro q7 q21 5 (Tropic.Step.cost q7 q4) 21 rfl rfl
     have q36 := @Iff.mp _ (¬Tropic.Cmp q7 q27 q4 q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
     have q37 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q36) q28
     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q21 _ q4 _ (@Tropic.spot_intro q7 q21 5 _ 21 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q23)) _ q37
     have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl))) _ q38
     have q43 := Tropic.spot_intro q7 q21 8 (Tropic.Op.sub q7 q8 B) 21 rfl rfl
     have q44 := @Iff.mp (1 ≤ B) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 B)) (Tropic.Op.leSub q7 q8 B) (Room.low room)
     have q48 := fun (q41 : ¬Tropic.Promo q7 true q8 B) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 6))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q8 _ (@Tropic.Lin.radd q7 q21 _ _
       (@Tropic.spot_intro q7 q21 8 _ 21 rfl rfl) B _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) (@Tropic.Op.subRow q7 q8 B))) _ q45 :);
       (Tropic.Lin.finish q7 q21 true q8 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
          (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) q46 0
          (@Tropic.checked q7 q21 _ 21 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
     have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) q9 (Tropic.Step.cmp_link _ q27 _ _ q49 q10) _ (@Tropic.Mag.plus q7 q21 _ _
       (@Tropic.Mag.weak q7 q21 _ _ q2 _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) (Enough.mod e) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q7 _ _ _
       (Tropic.Mag.leftMark _ _ _ _ q23))) _ (@Tropic.Mag.weak q7 q21 _ q27 q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) B _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q49 q10 q28)) (@Tropic.checked q7 q21 _ 21 rfl rfl)
     have q52 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) q5 q10 _ q39
       (@Tropic.checked q7 q21 _ 21 rfl rfl) :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q40) q50 :); (Tropic.Mag.finish _ _ q51 :)
     have q53 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q52)
     have q54 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q12) (@Iff.refl _) q53
     have q58 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q12 _ (Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) q11 _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) q4 _
       (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 q11)))
     have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl)
     have q72 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q71)
     have q75 := fun (q73 : Tropic.Good q7 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q73)
     have q87 := Tropic.Mag.marked _ _ _ _ _ q35 (Tropic.Mag.rootMark q7 q4)
     have q92 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rscale q7 q21 _ _ (@Tropic.spot_intro q7 q21 18 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 19 _ 21 rfl rfl) q17 _ (Tropic.spot_intro q7 q21 15 q17 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 18 _ 21 rfl rfl) (@Tropic.Op.subRow q7 _ q17)))
     have q94 := Iff.mp (@RTrop.le G 2 (Scale.res G P)) (And.left (OK.res v))
     have q95 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q17) (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q17)) (Tropic.Op.leSub q7 2 q17) q94
     have q96 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q21 19 _ 21 rfl rfl) q95
     have q99 := fun (q91 : ¬Tropic.Promo q7 true q8 q17) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 15 q17 21 rfl rfl) q91 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 15))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q96 :); (Tropic.Lin.finish q7 q21 true q8 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.spot (Nat.pow 21 15)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 21 19))))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q97) 1 (@Tropic.checked q7 q21 _ 21 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
     have q101 := @Iff.mp _ (Tropic.Cmp q7 q11 q17 q8) (@RTrop.grow G (Clock.d c) (Scale.res G P) 1) (And.right (OK.res v))
     have q106 := @fee_cap _ _ _ _ _ p _ _ D _ Z r h L room _ (pose i) _ hf
     have q107 := Tropic.Op.leSub q7 q15 q20
     have q108 := Iff.mp (@RTrop.le G _ _) q106
     have q109 := (Iff.mp q107 (by exact_mod_cast q108) : (Tropic.Good q7 true true (Tropic.Op.sub q7 q15 q20)))
     have q110 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q21 20 _ 21 rfl rfl) q109
     have q114 := @Iff.mp _ (Tropic.Good q7 true false q15) (@RTrop.le G 0 (Rig.fee r (ieval W i) F)) (@Rig.fee_nonneg G kx C I D X Z c r (ieval W i) F)
     have q128 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (hnatCast (Clock.S c)) (Scale.v G))
     have q129 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.rightMark _ _ _ _ q128)
     have q130 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (hnatCast (Clock.S c)) (Scale.v G))
     have q131 := Tropic.Mag.weak _ _ _ q27 _ _ q25 _ _ q22 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q26) q130
     have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q71) _ (Tropic.Mag.plus _ _ _ _ q129 _ q131)
     have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ q25 q32 q10 _ q132 q33
     have q135 := fun (q127 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q134 := (Tropic.Mag.joinOut _ _ _ _ q133 (@Tropic.Mag.forceOut q7 q21 _ _ q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q2 _
       (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) q127 q10 _ (@Tropic.Mag.weak q7 q21 _ _ q2 _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) (Enough.mod e) (Tropic.Step.cmp_z _ _ _ _ q9)
       (@Tropic.Mag.leftMark q7 _ _ _ q128)) (@Tropic.checked q7 q21 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q134 :)
     have q136 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q135)
     have q137 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 (q2 - q14)) (@Iff.refl _) q136
     have q138 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) q9 (Tropic.Step.cmp_link _ q27 _ _ q49 q10)
     have q141 := fun (q126 : Tropic.Promo q7 true q2 (q2 - q14)) => have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.weak q7 q21 _ q27 q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) B _
       (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q49 q10 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q21 _ q27 q2 _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 21 _ 21 rfl rfl)
       (@Tropic.Step.promo_cmp q7 q2 _ _ q126) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q7 _))) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q21 21 _ 21 rfl rfl) _ _
       (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q137 (@Tropic.Step.cmp_link q7 q27 q2 _ (@Tropic.Step.promo_cmp q7 q2 _ _ q126) (Tropic.Step.cmp_z _ _ _ _ q9)) _ q139 (@Tropic.checked q7 q21 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ q140 :)
     have q142 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q21 21 _ 21 rfl rfl) q141
     have q147 := fun (q145 : Tropic.Good q7 true true q2) => have q146 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast n) q145 :); (Tropic.Step.cmp_z _ _ _ _ q9 q146 :)
     have q149 := fun (q124 : ¬Tropic.Promo q7 true q2 q14) => have q125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 11 q14 21 rfl rfl) q124 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 11))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q2 _ (@Tropic.Lin.radd q7 q21 _ _
       (@Tropic.spot_intro q7 q21 21 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q7 q21 11 q14 21 rfl rfl) q2 _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) (@Tropic.Op.subRow q7 q2 q14))) _ q143 :);
       (Tropic.Lin.finish q7 q21 true q2 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot
          (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))))) q144 0
          (@Tropic.checked q7 q21 _ 21 rfl rfl) q147 :)
     have q150 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149)
     have q151 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 11 q14 21 rfl rfl) q150 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q7 q4)
     have q155 := Tropic.spot_intro q7 q21 23 (B - Scale.R.val (Scale.res G B)) 21 rfl rfl
     have q157 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (Clock.S c)))
     have q158 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) (Room.mod room) (Tropic.Step.cmp_link _ q27 _ _ q49 q10) (Tropic.Mag.rightMark _ _ _ _ q157)
     have q159 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 6))))) 21 rfl rfl
     have q161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q71) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.marked q7 q21 _ _ _ q22 (@Tropic.Mag.leftMark q7 _ _ _ q157)) _ (@Tropic.Mag.weak q7 q21 _ q27 _ _ q25 _ _ q22
       (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q7 _)))
     have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ q25 q32 q10 _ q161 q33
     have q164 := fun (q156 : ¬Tropic.Cmp q7 (Scale.v G) B q8) => have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q156 q10 _ q158 q159 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q162) :)
     have q165 := Tropic.Op.impApp _ _ (@Scale.res_approx G B) (Classical.byContradiction q164)
     have q166 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 (B - Scale.R.val (Scale.res G B))) (@Iff.refl _) q165
     have q168 := Tropic.spot_intro q7 q21 22 (Scale.R.val (Scale.res G B)) 21 rfl rfl
     have q169 := Tropic.Op.scaleMul q7 2 (Scale.R.val (Scale.res G B)) q19 1 2 rfl (Tropic.Op.castRow q7 2)
     have q170 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q21 16 q19 21 rfl rfl) _ _ q168 _ _ q169
     have q171 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ q155 _ _ q168 B _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) (@Tropic.Op.subRow q7 B _))) 2
     have q172 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q170) _ q171
     have q180 := fun (q178 : ¬Tropic.Good q7 true false q17) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q99) (Tropic.Step.sign_cover _ _ q178)
     have q190 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q49 q10 (Tropic.Mag.twoMark q7 (Scale.v G))
     have q212 := fun (q210 : Tropic.Good q7 true true q4) => have q211 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (Clock.q c)) q210 :); (Tropic.Step.cmp_z _ _ _ _ q36 q211 :)
     have q218 := fun (q1 : ¬Much (Clock.d c) q3 1) => have q62 := (fun (q61 : ¬Grow (Clock.d c) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q61) :); have q63 := (@Iff.mp _ (Tropic.Cmp q7 q11 q8 q16) (@RTrop.grow G (Clock.d c) 1 q3)
       (Classical.byContradiction q62) :); have q66 := (fun (q60 : Tropic.Good q7 false false q14) => have q64 := (Iff.mpr (@Tropic.Step.inv_good q7 q14 _ rfl _ _) q60 :); have q65 := (Tropic.Step.prod_right _ q15 _ q16
       (Tropic.Op.divRow q7 q15 q14) q64 :); (Tropic.Step.cmp_link _ _ _ _ q63 q10 q65 :) :); have q67 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q21 11 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 12 _ 21 rfl rfl) rfl q66 :);
       have q68 := (Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q67) :); have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.ofUnit q7 q21 q4 _ (@Tropic.Mag.ofMul q7 q21 q15 _ (@Tropic.spot_intro q7 q21 13 q15 21 rfl rfl) _ _
       (@Tropic.spot_intro q7 q21 12 _ 21 rfl rfl) q16 _ (@Tropic.spot_intro q7 q21 14 q16 21 rfl rfl) (Tropic.Op.divRow q7 q15 q14) (@Tropic.Step.cmp_link q7 q11 q8 q16 q63 q10))) :); have q116 := (fun
       (q113 : Tropic.Good q7 true true q15) => have q115 := (Tropic.Step.prod_left q7 q15 (Tropic.Op.inv q7 q14) q16 (Tropic.Op.divRow q7 q15 q14) (Tropic.Step.sign_zero _ _ q114 q113) :); (Tropic.Step.cmp_link _ _ _ _ q63 q10 q115 :) :);
       have q118 := (fun (q104 : ¬Tropic.Promo q7 true q15 q20) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q20 21 rfl rfl) q104 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 17))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q15 _ (@Tropic.Lin.radd q7 q21 _ _
       (@Tropic.spot_intro q7 q21 20 _ 21 rfl rfl) q20 _ (Tropic.spot_intro q7 q21 17 q20 21 rfl rfl) q15 _ (Tropic.spot_intro q7 q21 13 q15 21 rfl rfl) (@Tropic.Op.subRow q7 q15 q20))) _ q111 :); (Tropic.Lin.finish q7 q21 true q15 true
       (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q7 q21 13 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))))) q112 0 (@Tropic.checked q7 q21 _ 21 rfl rfl) q116 :) :);
       have q119 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118) :); have q122 := (fun (q120 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_link _ _ _ _ q63 q10 (@Tropic.Step.prod_left q7 q15 _ q16
       (Tropic.Op.divRow q7 q15 q14) q120) :); have q123 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q21 16 q19 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 15 q17 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 17 q20 21 rfl rfl) rfl
       (Tropic.Step.cmp_link _ q27 _ _ q119 q122) :); have q152 := (Tropic.Mag.ofUnit _ _ q4 _ q123 :); have q153 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q21 13 q15 21 rfl rfl) _ _
       (Tropic.spot_intro q7 q21 17 q20 21 rfl rfl) q119 q122 (Tropic.Mag.twoMark q7 q4) :); have q183 := (fun (q177 : Tropic.Good q7 true true q19) => have q181 := (Tropic.Step.prod_sign q7 q19 q17 q20 rfl true false q177
       (Classical.byContradiction q180) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q118) q181 :) :); have q189 := (fun (q187 : Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ q27 _ _ q119 q122
       (Tropic.Step.prod_left q7 q19 q17 q20 rfl q187) :); have q193 := (fun (q154 : ¬Tropic.Cmp q7 q27 q19 B) => have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q154 :);
       have q174 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q173 2 :); have q185 := (fun (q167 : ¬Tropic.Promo q7 false q19 (B - Scale.R.val (Scale.res G B))) => have q175 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q155 q167) 2 :); have q176 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q172) _ (Tropic.Lin.plus _ _ _ _ _ q174 _ q175) :);
       (Tropic.Lin.finish q7 q21 true q19 true (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.spot_intro q7 q21 16 q19 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 21 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 22)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot
       (Nat.pow 21 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) 2) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 21 23)) 2))) q176 0 (@Tropic.checked q7 q21 _ 21 rfl rfl) q183 :) :); have q186 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q185) :); have q191 := (Tropic.Mag.plus _ _ _ _ q190 _ (@Tropic.Mag.plus q7 q21 _ _
       (@Tropic.Mag.strong q7 q21 _ q27 B _ (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q21 16 q19 21 rfl rfl) q154 (Tropic.Step.cmp_link _ q27 _ _ q49 q10)) _ (@Tropic.Mag.weak q7 q21 _ q27 q19 _
       (Tropic.spot_intro q7 q21 16 q19 21 rfl rfl) _ _ q155 q186 q189 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ q155 _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q166
       (Tropic.Step.cmp_link _ q27 _ _ q186 q189) _ q191 (@Tropic.checked q7 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 16 q19 21 rfl rfl) _ _
       (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) (Classical.byContradiction q193) q189 (Tropic.Mag.twoMark q7 q4) :); have q195 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q152 _ q151) _ (Tropic.Mag.plus _ _ _ _ q153 _ q194) :);
       have q205 := (fun (q56 : Tropic.Promo q7 true q4 q11) => have q80 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q81 := (Tropic.Mag.weak _ _ _ q27 _ _
       (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) (Tropic.Step.cost_lb q7 q11) q80 (Tropic.Mag.rootMark q7 q27) :); have q82 := (Tropic.Mag.weak _ _ _ q27 _ _
       (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.rootMark q7 q27) :); have q85 := (fun
       (q70 : Tropic.Cmp q7 q27 q13 q8) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q70 q75 (Tropic.Mag.rootMark q7 q27) :);
       have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q76) (@Tropic.checked q7 q21 _ 21 rfl rfl) :); have q78 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q71) _ q78 :); have q83 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) :);
       have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) q36 q10 _ q83 (@Tropic.checked q7 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :);
       have q86 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q75 (Tropic.Mag.twoMark q7 q4) :); have q197 := (fun
       (q59 : Tropic.Cmp q7 q27 q11 q4) => have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) _ (@Tropic.Mag.plus q7 q21 q4 _ (@Tropic.Mag.weak q7 q21 q4 q27 q4 _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) _ _ q35
       (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q7 q4)) _ (@Tropic.Mag.weak q7 q21 q4 q27 q11 _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) q59 q80
       (Tropic.Mag.twoMark q7 q4))) :); have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) _ q88 (@Tropic.checked q7 q21 _ 21 rfl rfl) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 q16 21 rfl rfl) q63 q10 q89 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 15 q17 21 rfl rfl) _ _
       (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q101 (Tropic.Step.cmp_link _ q27 _ _ q100 q10) q89 :); have q103 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q90 _ q102) :); have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q21 6 B 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q2 21 rfl rfl) q9 (Tropic.Step.cmp_link _ q27 _ _ q49 q10) _ (Tropic.Mag.plus _ _ _ _ q103 _ q195) (@Tropic.checked q7 q21 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ q196 :) :); have q198 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) q197 :); have q202 := (fun (q57 : ¬Tropic.Promo q7 false q11 q12) =>
       have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) q57 :); have q200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q198 (Tropic.Pack.spot
       (Nat.pow 21 0)) q199 :); (Tropic.Lin.finish q7 q21 true q11 true (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.spot (Nat.pow 21 0))))
       (Tropic.Lin.plus _ _ _ _ _ q58 _ q200) 0 (@Tropic.checked q7 q21 _ 21 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q56) :) :); have q203 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q202) :);
       have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q54 (Tropic.Step.cmp_link _ q27 _ _ q203 q80) _ (@Tropic.Mag.plus q7 q21 _ _
       (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (Tropic.Mag.negUnit _ _ _ q71)) _ (@Tropic.Mag.scaleLB q7 q21 _ q11 _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl))) _ (@Tropic.Mag.plus q7 q21 _ _
       (@Tropic.Mag.weak q7 q21 _ q27 q13 _ (Tropic.spot_intro q7 q21 10 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q75 (Tropic.Mag.twoMark q7 (Scale.v G))) _
       (@Tropic.Mag.weak q7 q21 _ q27 q11 _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) q12 _ (Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) q203 q80 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q21 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) q205 :); have q214 := (fun (q55 : ¬Tropic.Promo q7 true q4 q12) =>
       have q207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) q55 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q206 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 0))) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q4 _ (@Tropic.Lin.radd q7 q21 q12 _ (@Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) q11 _ (@Tropic.spot_intro q7 q21 9 q11 21 rfl rfl) q4 _
       (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 q11))) _ q208 :); (Tropic.Lin.finish q7 q21 true q4 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) q209 0 (@Tropic.checked q7 q21 _ 21 rfl rfl) q212 :) :); have q215 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q214) :);
       have q216 := (Tropic.Step.cmp_link _ q27 _ _ q215 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q54 q216 _
       (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.strong q7 q21 _ q27 q8 _ (Tropic.spot_intro q7 q21 1 q8 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) q36 q10) _ (@Tropic.Mag.weak q7 q21 _ q27 q4 _
       (Tropic.spot_intro q7 q21 2 q4 21 rfl rfl) q12 _ (Tropic.spot_intro q7 q21 0 q12 21 rfl rfl) q215 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q21 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ q217 :)
     exact Classical.byContradiction q218)
  unfold Rig.fee Rig.spin at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := instHFiniteHFin n
   let qq3 := ravg fun (t : NSA.Obj.El (HFin n)) => width (Rig.warm r (ieval W i)) (Rig.cold r (ieval W i)) (ringBack (Rig.warm r (testRay W b i (hval t + OfNat.ofNat (nat_lit 1)))) (Rig.cold r (testRay W b i (hval t + OfNat.ofNat
     (nat_lit 1)))) F)
   have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
   let qq7 : (Hy ℝ) := hnatCast (Clock.S c)
   let qq8 := Scale.res G qq7
   let qq9 := Scale.R.val qq8
   let qq11 := qq7 - qq9
   let qq13 := Tropic.Step.one qq6
   have qq14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq17 := fun (qq15 : Tropic.Good qq6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq6 2) (Tropic.Step.of_zero _ _ true qq15)
   have qq18 := Tropic.Step.cmp_link qq6 (Scale.v G) 2 qq13 (@Scale.R.mod G 2) qq17
   have qq19 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 (Scale.v G) qq13) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
   let qq20 := Tropic.Step.cost qq6 qq7
   let qq21 := Scale.R.val qq3
   let qq22 := Tropic.Step.zero qq6
   let qq23 := qq3 - 0
   let qq24 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val qq23) (@Scale.R.val G 0)
   let qq25 := @Tropic.Op.sub qq6 qq24 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq21 (@Scale.R.val G 0))
   let qq26 := Tropic.Op.sub qq6 qq24 qq22
   let qq27 : (Hy ℝ) := hnatCast (Clock.q c)
   let qq28 := Scale.R.val (Scale.res G qq27)
   let qq29 := Tropic.Step.cost qq6 qq28
   let qq30 := qq9 * qq21
   let qq31 := width (Rig.warm r (ieval W i)) (Rig.cold r (ieval W i)) F
   let qq32 := qq31 / Scale.res G (hnatCast n)
   let qq33 := Flag.norm F ^ 2
   let qq34 := qq8 * qq32
   let qq35 := Tropic.Op.sub qq6 qq30 (Scale.R.val qq33 + Scale.R.val qq34)
   let qq36 := Tropic.Op.sub qq6 (Scale.R.val (Flag.norm F) ^ 2) (Scale.R.val (dim X))
   let qq37 := Scale.R.val (Scale.res G P)
   let qq38 := Tropic.Op.sub qq6 (Scale.R.val (dim X)) qq37
   let qq39 := Tropic.Op.sub qq6 2 qq37
   let qq40 := qq27 - qq28
   let qq41 := Scale.R.val qq31 / Scale.R.val (Scale.res G (hnatCast n))
   let qq42 := @Tropic.Basis.mk qq6 (nat_lit 27) (@Tropic.fork qq6 (nat_lit 14) (@Tropic.fork qq6 (nat_lit 6) (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq11) (Tropic.fork qq6 1 (fun h => qq9) fun h => qq7)) (Tropic.fork qq6 4
     (Tropic.fork qq6 3 (fun h => qq13) fun h => qq20) (Tropic.fork qq6 5 (fun h => Scale.v G) fun h => Tropic.Step.cost qq6 (Scale.v G)))) (@Tropic.fork qq6 (nat_lit 10) (@Tropic.fork qq6 (nat_lit 8) (@Tropic.fork qq6 (nat_lit 7) (fun
     (x70 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq21 (@Scale.R.val G 0)) (fun h => qq22)) (Tropic.fork qq6 9 (fun h => qq21) fun h => qq25)) (Tropic.fork qq6 12 (Tropic.fork qq6 11
     (fun h => qq24) fun h => qq26) (Tropic.fork qq6 13 (fun h => qq29) fun h => qq27)))) (Tropic.fork qq6 21 (Tropic.fork qq6 17 (Tropic.fork qq6 15 (fun h => qq28) (Tropic.fork qq6 16 (fun h => Tropic.Step.cost qq6 qq27) fun h => qq30))
     (Tropic.fork qq6 19 (Tropic.fork qq6 18 (fun h => Scale.R.val (Flag.norm F) ^ 2) fun h => qq9 * Scale.R.val qq32) (Tropic.fork qq6 20 (fun h => Scale.R.val qq33 + Scale.R.val qq34) fun h => qq35))) (Tropic.fork qq6 25
     (Tropic.fork qq6 23 (Tropic.fork qq6 22 (fun h => qq36) fun h => Scale.R.val (dim X)) (Tropic.fork qq6 24 (fun h => qq38) fun h => qq37)) (Tropic.fork qq6 27 (Tropic.fork qq6 26 (fun h => 2) fun h => qq39) (Tropic.fork qq6 28 (fun h =>
     qq40) fun h => qq41)))))
   have qq43 := Tropic.spot_intro qq6 qq42 5 (Scale.v G) 27 rfl rfl
   have qq44 := Tropic.spot_intro qq6 qq42 6 (Tropic.Step.cost qq6 (Scale.v G)) 27 rfl rfl
   have qq45 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 qq7 (Scale.v G))
   let qq46 := Tropic.Step.two qq6
   have qq47 := Tropic.Mag.weak _ _ _ qq46 _ _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ qq19) qq45
   have qq48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 _ _ _ _ (@Tropic.spot_intro qq6 _ 6 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq6 _ qq7 _ (@Tropic.Mag.rootMark qq6 _))) _ qq47
   have qq49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 3 qq13 27 rfl rfl))) _ qq48
   have qq50 := Tropic.checked qq6 qq42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) 27 rfl rfl
   have qq51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ qq43 qq19 qq18 _ qq49 qq50
   have qq52 := @Iff.mp _ (¬Tropic.Cmp qq6 qq27 qq7 qq13) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
   have qq53 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq52) qq45
   have qq54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq42 _ qq7 _ (@Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) (@Tropic.Mag.leftMark qq6 _ qq7 _ (@Tropic.Mag.rootMark qq6 _))) _ qq53
   have qq55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq42 _ _ (@Tropic.Mag.ofOne qq6 qq42 _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl))) _ qq54
   have qq58 := fun (qq12 : ¬Tropic.Cmp qq6 (Scale.v G) qq7 qq13) => have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) qq12 qq18 _ qq55
     (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq51 qq56) :)
   have qq59 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq7) (Classical.byContradiction qq58)
   have qq60 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq13 qq11) (@Iff.refl _) qq59
   have qq62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl)
   have qq63 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq62)
   have qq64 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl)
   have qq68 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq52) (Tropic.Mag.twoMark qq6 qq27)
   have qq69 := Tropic.Mag.ofUnit _ _ qq27 _ qq62
   have qq72 := fun (qq65 : Tropic.Cmp qq6 qq46 qq20 qq13) => have qq66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) _ (@Tropic.Mag.plus qq6 qq42 qq27 _ (@Tropic.Mag.ofUnit qq6 qq42 qq27 _
     (Tropic.Mag.negUnit _ _ _ qq62)) _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq20 _ (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) qq13 _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq65 (@Tropic.Step.cmp_link qq6 qq46 qq7 qq20
     (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq52)) (@Tropic.Mag.twoMark qq6 qq27))) (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); have qq67 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) qq66 :); have qq70 := (Tropic.Mag.plus _ _ _ _ qq67 _ qq68 :); have qq71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) qq52 qq18 _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq70) (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq71 :)
   have qq73 := Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq52)
   have qq74 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 4 qq20 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) (Tropic.Step.cost_ub _ _ qq72) qq73 (Tropic.Mag.twoMark qq6 (Scale.v G))
   have qq78 := fun (qq10 : Tropic.Promo qq6 true qq7 qq11) => have qq61 := (Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq10) (Tropic.Step.cmp_z _ _ _ _ qq52) :); have qq75 := (Tropic.Mag.weak _ _ _ qq46 _ _
     (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 0 qq11 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq10) (Tropic.Step.cmp_z _ _ _ _ qq52) (Tropic.Mag.twoMark qq6 (Scale.v G)) :);
     have qq76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq63 _ qq64) _ (Tropic.Mag.plus _ _ _ _ qq74 _ qq75) :); have qq77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 0 qq11 27 rfl rfl) _ _
     (@Tropic.spot_intro qq6 _ 3 _ 27 rfl rfl) qq60 qq61 _ qq76 (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq77 :)
   have qq79 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 0 qq11 27 rfl rfl) qq78
   have qq84 := fun (qq82 : Tropic.Good qq6 true true qq7) => have qq83 := (Tropic.Step.sign_zero qq6 qq7 (trop_hnatCast (Clock.S c)) qq82 :); (Tropic.Step.cmp_z _ _ _ _ qq52 qq83 :)
   have qq86 := fun (qq4 : ¬Tropic.Promo qq6 true qq7 qq9) => have qq80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (@Tropic.Lin.ofNotPromo qq6 _ qq7 _ qq9 _
     (@Tropic.spot_intro qq6 _ 1 qq9 27 rfl rfl) qq4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) qq79 :); have qq81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 _ _ qq7 _ (@Tropic.Lin.radd qq6 _ _ _
     (@Tropic.spot_intro qq6 _ 0 _ 27 rfl rfl) qq9 _ (@Tropic.spot_intro qq6 _ 1 qq9 27 rfl rfl) qq7 _ (@Tropic.spot_intro qq6 _ 2 qq7 27 rfl rfl) (@Tropic.Op.subRow qq6 qq7 qq9))) _ qq80 :);
     (Tropic.Lin.finish qq6 qq42 true qq7 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro qq6 _ 2 qq7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
        (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) qq81 0
        (@Tropic.checked qq6 qq42 _ 27 rfl rfl) qq84 :)
   have qq88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq86)
   have qq89 := Tropic.Step.cmp_link _ qq46 _ _ qq88 (Tropic.Step.cmp_z _ _ _ _ qq52)
   have qq91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 _ _ (@Tropic.spot_intro qq6 qq42 7 _ 27 rfl rfl) qq22 _ (@Tropic.spot_intro qq6 qq42 8 qq22 27 rfl rfl) qq21 _
     (@Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) (@Tropic.Op.subRow qq6 qq21 qq22))) _ (@Tropic.Lin.radd qq6 qq42 qq25 _ (@Tropic.spot_intro qq6 qq42 10 qq25 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 7 _ 27 rfl rfl) qq24 _
     (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) (@Tropic.Op.subRow qq6 qq24 _))
   have qq92 := Tropic.Lin.ofGood _ _ false qq24 false _ _ (Tropic.spot_intro qq6 qq42 8 qq22 27 rfl rfl) rfl
   have qq93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq24 _ qq91) (Tropic.Pack.spot (Nat.pow 27 8)) qq92
   have qq100 := Tropic.Lin.ofZero _ _ false qq24 _ (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 qq26 _ (@Tropic.spot_intro qq6 qq42 12 qq26 27 rfl rfl) qq22 _ (Tropic.spot_intro qq6 qq42 8 qq22 27 rfl rfl) qq24 _
     (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) (@Tropic.Op.subRow qq6 qq24 qq22)))
   have qq114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq42 qq25 _ (Tropic.spot_intro qq6 qq42 10 qq25 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 7 _ 27 rfl rfl) qq24 _ (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl)
     (@Tropic.Op.subRow qq6 qq24 _)) _ (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 qq26 _ (Tropic.spot_intro qq6 qq42 12 qq26 27 rfl rfl) qq22 _ (Tropic.spot_intro qq6 qq42 8 qq22 27 rfl rfl) qq24 _
     (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) (@Tropic.Op.subRow qq6 qq24 qq22)))
   have qq115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 _ _ (@Tropic.spot_intro qq6 qq42 7 _ 27 rfl rfl) qq22 _ (Tropic.spot_intro qq6 qq42 8 qq22 27 rfl rfl) qq21 _
     (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) (@Tropic.Op.subRow qq6 qq21 qq22))) _ qq114
   have qq116 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) qq22)
   have qq117 := Tropic.Lin.ofGood _ _ _ qq26 _ _ _ (Tropic.spot_intro qq6 qq42 8 qq22 27 rfl rfl) qq116
   have qq118 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) qq117 2
   have qq119 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq26 _ qq115) _ qq118
   have qq137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq42 _ _ _ qq44 (@Tropic.Mag.rightMark qq6 _ qq27 _ (@Tropic.Mag.rootMark qq6 _))) _ (@Tropic.Mag.weak qq6 qq42 _ qq46 _ _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq6 (Scale.v G))
     (Tropic.Step.cmp_z _ _ _ _ qq19) (@Tropic.Mag.twoMark qq6 _))
   have qq138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq42 _ _ qq62) _ qq137
   have qq139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ qq43 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))) qq18 _ qq138 qq50
   have qq140 := Tropic.spot_intro qq6 qq42 16 (Tropic.Step.cost qq6 qq27) 27 rfl rfl
   have qq141 := @Iff.mp _ (¬Tropic.Cmp qq6 qq46 qq27 qq13) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have qq142 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 qq27 (Scale.v G))
   have qq143 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) _ _ qq140 (Tropic.Step.cost_lb qq6 qq27) (Tropic.Step.cmp_z _ _ _ _ qq141) qq142
   have qq144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq42 _ qq27 _ (@Tropic.spot_intro qq6 qq42 16 _ 27 rfl rfl) (@Tropic.Mag.leftMark qq6 _ qq27 _ (@Tropic.Mag.rootMark qq6 _))) _ qq143
   have qq145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq42 _ _ qq62) _ qq144
   have qq148 := fun (qq136 : ¬Tropic.Cmp qq6 (Scale.v G) qq27 qq13) => have qq146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) qq136 qq18 _ qq145
     (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq139 qq146) :)
   have qq149 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq27) (Classical.byContradiction qq148)
   have qq150 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq13 qq40) (@Iff.refl _) qq149
   have qq152 := Tropic.Lin.ofZero _ _ true qq28 _ (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 qq40 _ (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) qq28 _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) qq27 _
     (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) (@Tropic.Op.subRow qq6 qq27 qq28)))
   have qq154 := Tropic.Lin.ofZero _ _ true qq39 _ (@Tropic.Lin.rzPlus qq6 qq42 _ (@Tropic.Lin.rscale qq6 qq42 _ _ (@Tropic.spot_intro qq6 qq42 26 _ 27 rfl rfl) qq13 _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) 1 2
     (Tropic.Op.castRow qq6 2)) _ (@Tropic.Lin.radd qq6 qq42 qq39 _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) qq37 _ (@Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 26 _ 27 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq37)))
   have qq157 := fun (qq155 : ¬Tropic.Good qq6 true false qq13) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq155)
   have qq158 := Tropic.Lin.ofGood _ _ _ qq39 _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) (Classical.byContradiction qq157)
   have qq159 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 3)) qq158 2
   have qq162 := Tropic.Mag.ofUnit _ _ qq46 _ (Tropic.Mag.negUnit _ _ _ qq62)
   have qq165 := fun (qq163 : Tropic.Good qq6 false false qq29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq163)
   have qq175 := fun (qq172 : Tropic.Promo qq6 true qq27 qq40) => have qq173 := (Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq172) (Tropic.Step.cmp_z _ _ _ _ qq141) :); have qq174 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq150 qq173 _ (@Tropic.Mag.plus qq6 qq42 _ _ (@Tropic.Mag.strong qq6 qq42 _ qq46 qq13 _
     (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq27 _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) qq141 qq18) _ (@Tropic.Mag.weak qq6 qq42 _ qq46 qq27 _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) qq40 _
     (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq172) (Tropic.Step.cmp_z _ _ _ _ qq141) (Tropic.Mag.twoMark qq6 (Scale.v G)))) (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq174 :)
   have qq176 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) qq175
   have qq181 := fun (qq179 : Tropic.Good qq6 true true qq27) => have qq180 := (Tropic.Step.sign_zero qq6 qq27 (trop_hnatCast (Clock.q c)) qq179 :); (Tropic.Step.cmp_z _ _ _ _ qq141 qq180 :)
   have qq183 := fun (qq170 : ¬Tropic.Promo qq6 true qq27 qq28) => have qq171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) qq170 :); have qq177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 15))) qq171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))) qq176 :); have qq178 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq42 _ qq27 _ (@Tropic.Lin.radd qq6 qq42 qq40 _
     (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) qq28 _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) qq27 _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) (@Tropic.Op.subRow qq6 qq27 qq28))) _ qq177 :);
     (Tropic.Lin.finish qq6 qq42 true qq27 true (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot
        (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))))) qq178 0
        (@Tropic.checked qq6 qq42 _ 27 rfl rfl) qq181 :)
   have qq184 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq183)
   have qq185 := Tropic.Step.cmp_link _ qq46 _ _ qq184 (Tropic.Step.cmp_z _ _ _ _ qq141)
   have qq186 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) (Tropic.Step.cost_lb qq6 qq28) qq185 (Tropic.Mag.rootMark qq6 qq46)
   have qq187 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) qq184 (Tropic.Step.cmp_z _ _ _ _ qq141) (Tropic.Mag.rootMark qq6 qq46)
   have qq190 := fun (qq161 : Tropic.Cmp qq6 qq46 qq29 qq13) => have qq166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq161 qq165
     (Tropic.Mag.rootMark qq6 qq46) :); have qq167 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq162 _ qq166) (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :);
     have qq168 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) qq167 :); have qq169 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq46 _ qq62) _ qq168 :); have qq188 := (Tropic.Mag.plus _ _ _ _ qq169 _
     (Tropic.Mag.plus _ _ _ _ qq186 _ qq187) :); have qq189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) qq141 qq18 _ qq188
     (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq189 :)
   have qq191 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) (Tropic.Step.cost_ub _ _ qq190) qq165 (Tropic.Mag.twoMark qq6 qq27)
   have qq192 := Tropic.Mag.marked _ _ _ _ _ qq140 (Tropic.Mag.rootMark qq6 qq27)
   have qq198 := Tropic.Lin.ofZero _ _ true qq13 _ (@Tropic.Lin.rzPlus qq6 qq42 _ (@Tropic.Lin.rscale qq6 qq42 _ _ (@Tropic.spot_intro qq6 qq42 26 _ 27 rfl rfl) qq13 _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) 1 2
     (Tropic.Op.castRow qq6 2)) _ (@Tropic.Lin.radd qq6 qq42 qq39 _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) qq37 _ (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 26 _ 27 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq37)))
   have qq200 := Iff.mp (@RTrop.le G 2 (Scale.res G P)) (And.left (OK.res v))
   have qq201 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) qq37) (Tropic.Good qq6 true true qq39) (Tropic.Op.leSub qq6 2 qq37) qq200
   have qq202 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) qq201
   have qq205 := fun (qq197 : ¬Tropic.Promo qq6 true qq13 qq37) => have qq199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) qq197 :); have qq203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 25))) qq199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) qq202 :);
     (Tropic.Lin.finish qq6 qq42 true qq13 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 26)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Lin.plus _ _ _ _ _ qq198 _ qq203) 1 (@Tropic.checked qq6 qq42 _ 27 rfl rfl)
        (Tropic.Step.pos_one qq6) :)
   have qq206 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq205)
   have qq207 := @Iff.mp _ (Tropic.Cmp qq6 qq28 qq37 qq13) (@RTrop.grow G (Clock.d c) (Scale.res G P) 1) (And.right (OK.res v))
   have qq211 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq42 _ _ (@Tropic.spot_intro qq6 qq42 18 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 19 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 20 _ 27 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 qq35 _ (@Tropic.spot_intro qq6 qq42 21 qq35 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 20 _ 27 rfl rfl) qq30 _ (Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl)
     (@Tropic.Op.subRow qq6 qq30 _)) _ (@Tropic.Lin.radd qq6 qq42 qq36 _ (@Tropic.spot_intro qq6 qq42 22 qq36 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 23 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 18 _ 27 rfl rfl)
     (@Tropic.Op.subRow qq6 _ _)))
   have qq212 := Tropic.spot_intro qq6 qq42 23 (Scale.R.val (dim X)) 27 rfl rfl
   have qq213 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq42 24 qq38 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) _ _ qq212 (Tropic.Op.subRow qq6 (Scale.R.val (dim X)) qq37)
   have qq214 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.rscale qq6 qq42 _ _ (@Tropic.spot_intro qq6 qq42 26 _ 27 rfl rfl) qq13 _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) 1 2 (Tropic.Op.castRow qq6 2))) _
     (@Tropic.Lin.rzNeg qq6 qq42 _ (@Tropic.Lin.radd qq6 qq42 qq39 _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) qq37 _ (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 26 _ 27 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq37)))
   have qq215 := Tropic.Lin.rzPlus _ _ _ qq211 _ (Tropic.Lin.rzPlus _ _ _ qq213 _ qq214)
   have qq217 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 1 qq9 27 rfl rfl) qq88 (Tropic.Step.cmp_z _ _ _ _ qq52) (Tropic.Mag.twoMark qq6 qq27)
   have qq227 := fun (qq225 : Tropic.Cmp qq6 qq28 qq13 qq41) => Iff.mp (@Iff.refl _) q (@Iff.mpr _ _ (@RTrop.grow G _ _ qq32) qq225)
   have qq241 := @Iff.mp (Scale.R.val (qq8 * qq3) ≤ Scale.R.val (qq33 + qq34)) (Tropic.Good qq6 true true qq35) (@Tropic.Op.leSub qq6 qq30 _) (@Iff.mp _ _ (@RTrop.le G _ _) k)
   have qq242 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (Tropic.spot_intro qq6 qq42 21 qq35 27 rfl rfl) qq241
   have qq243 := Tropic.Op.leSub qq6 (Scale.R.val (Flag.norm F) ^ 2 :) (Scale.R.val (dim X))
   have qq244 := @Iff.mp (Scale.R.val qq33 ≤ Scale.R.val (dim X)) (Tropic.Good qq6 true true qq36) qq243 (@Iff.mp _ _ (@RTrop.le G qq33 _) (@norm_unit G kx C X F hf))
   have qq245 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (Tropic.spot_intro qq6 qq42 22 qq36 27 rfl rfl) qq244
   have qq246 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) qq242 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) qq245
   have qq247 := Iff.mp (@RTrop.le G (dim X) (Scale.res G P)) (@Rig.Laser.dim_x G kx C c X Z I D r P p h L)
   have qq248 := @Iff.mp _ (Tropic.Good qq6 true true qq38) (Tropic.Op.leSub qq6 (Scale.R.val (dim X)) qq37) qq247
   have qq249 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (Tropic.spot_intro qq6 qq42 24 qq38 27 rfl rfl) qq248
   have qq271 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq183)
   have qq281 := fun (qq1 : ¬AlmostLE (Clock.d c) qq3 0) => have qq97 := (fun (qq96 : ¬Grow (Clock.d c) 1 (max qq23 0)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq96) :); have qq98 := (@Iff.mp _ (Tropic.Cmp qq6 qq28 qq13 qq24)
     (@RTrop.grow G _ _ _) (Classical.byContradiction qq97) :); have qq104 := (fun (qq99 : ¬Tropic.Good qq6 false false qq25) => have qq101 := (Tropic.Lin.ofGood _ _ false qq24 false _ _ (Tropic.spot_intro qq6 qq42 12 qq26 27 rfl rfl)
     (@Tropic.Op.maxComp qq6 _ qq22 qq99) :); have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) qq92 (Tropic.Pack.spot (Nat.pow 27 12)) qq101 :); (Tropic.Lin.finish qq6 qq42 false qq24 false (Tropic.Pack.spot
     (Nat.pow 27 11)) (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Lin.plus _ _ _ _ _ qq100 _ qq102) 0 (@Tropic.checked qq6 qq42 _ 27 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) :) :); have qq106 := (fun (qq95 : Tropic.Cmp qq6 qq46 qq24 qq25) => Tropic.Step.cmp_link _ _ _ _ qq95 (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) (Classical.byContradiction qq104) :);
     have qq107 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq42 10 qq25 27 rfl rfl) qq106 :); have qq110 := (fun (qq90 : ¬Tropic.Cmp qq6 qq46 qq24 qq21) => have qq94 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) qq90 :); have qq108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) qq94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) qq107 :);
     (Tropic.Lin.finish qq6 qq42 false qq24 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))
     (Tropic.Lin.plus _ _ _ _ _ qq93 _ qq108) 0 (@Tropic.checked qq6 qq42 _ 27 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) :) :); have qq111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq110)
     (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) :); have qq121 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq104) :); have qq122 := (Tropic.Lin.ofGood _ _ _ qq26 _ _ _ (Tropic.spot_intro qq6 qq42 10 qq25 27 rfl rfl) qq121 :);
     have qq129 := (fun (qq124 : Tropic.Good qq6 true true qq26) => have qq125 := (Tropic.Step.sign_zero _ qq26 (@Tropic.Op.maxY qq6 _ qq22) qq124 :); have qq126 := (Tropic.Lin.ofGood _ _ false qq24 false _ _
     (Tropic.spot_intro qq6 qq42 12 qq26 27 rfl rfl) qq125 :); have qq127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) qq92 (Tropic.Pack.spot (Nat.pow 27 12)) qq126 :); (Tropic.Lin.finish qq6 qq42 false qq24 false
     (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Lin.plus _ _ _ _ _ qq100 _ qq127) 0 (@Tropic.checked qq6 qq42 _ 27 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) :) :); have qq131 := (fun (qq113 : ¬Tropic.Promo qq6 true qq26 qq21) => have qq120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) qq113 :);
     have qq123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) qq120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) qq122 :); (Tropic.Lin.finish qq6 qq42 true qq26 true (Tropic.Pack.spot
     (Nat.pow 27 12)) (Tropic.spot_intro qq6 qq42 12 qq26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
     (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 27 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Lin.plus _ _ _ _ _ qq119 _ qq123) 0
     (@Tropic.checked qq6 qq42 _ 27 rfl rfl) qq129 :) :); have qq133 := (fun (qq112 : ¬Tropic.Good qq6 true false qq21) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq131) (Tropic.Step.sign_cover _ _ qq112) :);
     have qq196 := (Tropic.Mag.ofUnit _ _ qq27 _ (@Tropic.Mag.negUnit qq6 qq42 _ (@Tropic.Mag.ofMul qq6 qq42 qq9 _ (@Tropic.spot_intro qq6 qq42 1 qq9 27 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) qq30 _
     (@Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl) rfl (@Tropic.Step.prod_nz qq6 qq9 qq21 qq30 rfl qq89 qq111))) :); have qq229 := (Tropic.Step.prod_nz qq6 qq9 qq21 qq30 rfl qq89 qq111 :); have qq232 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) qq98 qq18 (Tropic.Mag.rootMark qq6 qq28) :); have qq233 := (Tropic.Mag.plus _ _ _ _ qq232 _ (@Tropic.Mag.ofUnit qq6 qq42 qq28 _
     (@Tropic.Mag.negUnit qq6 qq42 _ (@Tropic.Mag.ofMul qq6 qq42 qq9 _ (Tropic.spot_intro qq6 qq42 1 qq9 27 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) qq30 _
     (Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl) rfl qq229))) :); have qq237 := (fun (qq224 : Tropic.Promo qq6 true qq30 (qq9 * Scale.R.val qq32)) => have qq231 := (fun (qq228 : Tropic.Good qq6 false false qq41) =>
     Tropic.Step.cmp_link _ qq46 _ _ (@Tropic.Step.promo_cmp qq6 qq30 _ _ qq224) qq229 (@Tropic.Step.prod_right qq6 qq9 qq41 _ rfl qq228) :); have qq234 := (Tropic.Mag.ofUnit _ _ qq28 _ (@Tropic.Mag.ofMul qq6 qq42 qq9 _
     (Tropic.spot_intro qq6 qq42 1 qq9 27 rfl rfl) qq41 _ (Tropic.spot_intro qq6 qq42 29 qq41 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 19 _ 27 rfl rfl) rfl (@Tropic.Step.cmp_link qq6 qq46 qq30 _
     (@Tropic.Step.promo_cmp qq6 qq30 _ _ qq224) qq229)) :); have qq235 := (Tropic.Mag.plus _ _ _ _ qq234 _ (@Tropic.Mag.plus qq6 qq42 qq28 _ (@Tropic.Mag.weak qq6 qq42 qq28 qq46 qq24 _ (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) qq21 _
     (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) (Classical.byContradiction qq110) (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) (@Tropic.Mag.twoMark qq6 qq28)) _ (@Tropic.Mag.weak qq6 qq42 qq28 qq46 qq30 _
     (Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq42 19 _ 27 rfl rfl) (@Tropic.Step.promo_cmp qq6 qq30 _ _ qq224) qq229 (@Tropic.Mag.twoMark qq6 qq28))) :); have qq236 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq42 29 qq41 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq227 qq231 _ (Tropic.Mag.plus _ _ _ _ qq233 _ qq235) (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq236 :) :);
     have qq238 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq42 19 _ 27 rfl rfl) qq237 :); have qq276 := (fun (qq135 : ¬Tropic.Good qq6 true true qq30) => have qq267 := (fun (qq153 : Tropic.Cmp qq6 qq46 qq28 qq27) =>
     have qq193 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq191 _ qq192) _ (@Tropic.Mag.plus qq6 qq42 qq27 _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq27 _ (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) _ _ qq140
     (Tropic.Step.cost_lb qq6 qq27) (Tropic.Step.cmp_z _ _ _ _ qq141) (Tropic.Mag.twoMark qq6 qq27)) _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq28 _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) qq27 _
     (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) qq153 qq185 (Tropic.Mag.twoMark qq6 qq27))) :); have qq194 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) _ qq193
     (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); have qq195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) qq98 qq18 qq194 :);
     have qq208 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq207 (Tropic.Step.cmp_link _ qq46 _ _ qq206 qq18) qq194 :);
     have qq209 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq195) _ (Tropic.Mag.plus _ _ _ _ qq196 _ qq208) :); have qq221 := (fun (qq216 : Tropic.Cmp qq6 qq46 qq30 qq13) => have qq218 := (Tropic.Mag.plus _ _ _ _ qq217 _
     (@Tropic.Mag.plus qq6 qq42 qq27 _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq24 _ (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) (Classical.byContradiction qq110)
     (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) (Tropic.Mag.twoMark qq6 qq27)) _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq30 _ (Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl) qq13 _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq216
     (@Tropic.Step.prod_nz qq6 qq9 qq21 qq30 rfl qq89 qq111) (Tropic.Mag.twoMark qq6 qq27))) :); have qq219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq42 qq27 _ qq69 _ (@Tropic.Mag.plus qq6 qq42 qq27 _ qq195 _ qq196)) _ qq218 :);
     have qq220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) qq52 qq18 _ qq219 (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq220 :) :); have qq222 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq221 :); have qq223 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 3))) qq222 2 :); have qq239 := (Tropic.Lin.plus _ _ _ _ _ qq223 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) qq238 :); have qq240 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq30 _ qq215) _ qq239 :);
     have qq254 := (fun (qq210 : ¬Tropic.Cmp qq6 qq46 qq30 qq39) => have qq250 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) qq210 :); have qq251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 24))) qq249 (Tropic.Pack.spot (Nat.pow 27 27)) qq250 :); have qq252 := (Tropic.Lin.plus _ _ _ _ _ qq240 _ (Tropic.Lin.plus _ _ _ _ _ qq246 _ qq251) :); (Tropic.Lin.finish qq6 qq42 true qq30 true
     (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18))
     (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 27 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot
     (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Pack.spot
     (Nat.pow 27 27))))) qq252 0 (@Tropic.checked qq6 qq42 _ 27 rfl rfl) qq135 :) :); have qq255 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 17 qq30 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl)
     (Classical.byContradiction qq254) qq229 (Tropic.Mag.twoMark qq6 qq27) :); have qq256 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq254) qq229 :); have qq260 := (fun (qq160 : Tropic.Cmp qq6 qq46 qq39 qq37) =>
     have qq257 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) qq160 qq256 (Tropic.Mag.twoMark qq6 qq27) :); have qq258 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq6 qq42 qq27 _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq7 _ (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) qq9 _ (@Tropic.spot_intro qq6 qq42 1 qq9 27 rfl rfl) qq88 (Tropic.Step.cmp_z _ _ _ _ qq52)
     (Tropic.Mag.twoMark qq6 qq27)) _ (@Tropic.Mag.weak qq6 qq42 qq27 qq46 qq24 _ (Tropic.spot_intro qq6 qq42 11 qq24 27 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq42 9 qq21 27 rfl rfl) (Classical.byContradiction qq110)
     (Tropic.Step.cmp_link _ _ _ _ qq98 qq18) (Tropic.Mag.twoMark qq6 qq27))) _ (Tropic.Mag.plus _ _ _ _ qq255 _ qq257) :); have qq259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq42 2 qq7 27 rfl rfl) qq52 qq18 _ (Tropic.Mag.plus _ _ _ _ qq209 _ qq258) (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq259 :) :); have qq261 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq6 qq42 25 qq37 27 rfl rfl) qq260 :); have qq262 := (Tropic.Lin.plus _ _ _ _ _ qq159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) qq261 :); have qq265 := (fun (qq263 : Tropic.Good qq6 true false qq39) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq254) qq229 (Tropic.Step.sign_zero _ _ qq263 qq201) :); (Tropic.Lin.finish qq6 qq42 true qq39 false (Tropic.Pack.spot (Nat.pow 27 27))
     (Tropic.spot_intro qq6 qq42 27 qq39 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 2)))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) (Tropic.Lin.plus _ _ _ _ _ qq154 _ qq262) 0 (@Tropic.checked qq6 qq42 _ 27 rfl rfl) qq265 :) :); have qq268 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq6 qq42 14 qq27 27 rfl rfl) qq267 :); have qq273 := (fun (qq151 : ¬Tropic.Promo qq6 false qq28 qq40) => have qq269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) qq151 :);
     have qq270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) qq268 (Tropic.Pack.spot (Nat.pow 27 28)) qq269 :); (Tropic.Lin.finish qq6 qq42 true qq28 true (Tropic.Pack.spot (Nat.pow 27 15))
     (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.spot (Nat.pow 27 28)))) (Tropic.Lin.plus _ _ _ _ _ qq152 _ qq270) 0 (@Tropic.checked qq6 qq42 _ 27 rfl rfl) qq271 :) :);
     have qq274 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq273) :); have qq275 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq42 3 qq13 27 rfl rfl) qq150
     (Tropic.Step.cmp_link _ qq46 _ _ qq274 qq185) _ (@Tropic.Mag.plus qq6 qq42 _ _ (@Tropic.Mag.plus qq6 qq42 _ _ qq63 _ (@Tropic.Mag.scaleLB qq6 qq42 _ qq28 _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl))) _
     (@Tropic.Mag.plus qq6 qq42 _ _ (@Tropic.Mag.weak qq6 qq42 _ qq46 qq29 _ (Tropic.spot_intro qq6 qq42 13 qq29 27 rfl rfl) qq28 _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) (Tropic.Step.cost_ub _ _ qq190) qq165
     (Tropic.Mag.twoMark qq6 (Scale.v G))) _ (@Tropic.Mag.weak qq6 qq42 _ qq46 qq28 _ (Tropic.spot_intro qq6 qq42 15 qq28 27 rfl rfl) qq40 _ (Tropic.spot_intro qq6 qq42 28 qq40 27 rfl rfl) qq274 qq185 (Tropic.Mag.twoMark qq6 (Scale.v G)))))
     (@Tropic.checked qq6 qq42 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq275 :) :); have qq279 := (fun (qq87 : Tropic.Good qq6 true false qq9) => have qq134 := (Tropic.Step.prod_sign qq6 qq9 qq21 qq30 rfl false false qq87
     (Classical.byContradiction qq133) :); have qq277 := (Tropic.Step.sign_zero _ _ qq134 (Classical.byContradiction qq276) :); (Tropic.Step.prod_nz qq6 qq9 qq21 qq30 rfl qq89 qq111 qq277 :) :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq86) (Tropic.Step.sign_cover _ _ qq279) :)
   exact Classical.byContradiction qq281)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Random merge return has negligible mean width against each child.
Use bend averaged over just that coefficient; step scaled by S to absorb
the additive squared-norm fee. -/
theorem temper (v : OK c P) (L : r.Laser P p h) (room : Room c B)
    (e : Enough c B n) [Testable (Coeff c n)] [Nonempty (Coeff c n)]
    (W : Rays c I) (pose : ∀ i, Pose c P B (W i)) (i : HFin c.q)
    {F : X.Flag} (hf : F.Within 0 1) :
    ravg (fun b : Coeff c n => r.fee (W i) (r.spin (merge W b) F)) ≤ₐ[c.d] 0 := by
  have := e.small
  have := e.seed.ne
  rw [Deck.refresh (lf := by (set_option backward.isDefEq.respectTransparency false in
                              let q5 := Coeff c n
                              have q11 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
                              have q15 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)))
                              exact fun (q1 : Probe) => have q23 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                (Ray I)) (ieval W i) q2 :); have q8 := (Plot.app (@Rig.legal_fee G kx C I D X Z c r q2) q7 :); have q10 := (fun (q9 : NSA.Obj.El q2.obj) => @overlay._proof_1 G c I W (charge (q4 q9)) :);
                                have q12 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) q2 :); have q14 := (fun (q13 : NSA.Obj.El q2.obj) => @charge._proof_1 G c n
                                (q4 q13) :); have q16 := (@legal_auto _ _ _ q15 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) q2 :);
                                have q17 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2) q16 q6 :); have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.1.2 → ℕ) _ _ (fun i => charge (q4 i)) q12
                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q17) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Rays c I)) W q2 :); have q20 := (Transfer.Prog.plot_push _ (fun ρ =>
                                Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q18 q19 :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (@Rig.legal_spin G kx C I D X Z c r q2) (fun i => merge W (q4 i))
                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q20) :); have q22 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q2 :); (Plot.app q8 (Plot.app q21 q22) :) :);
                                (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                   Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 b => Rig.fee r (ieval W i) (Rig.spin r (merge W b) F)) q23 :))) (hval i) (fun b : Coeff c n => r.fee (W i) (r.spin (merge W b) F))]
  (suffices q0 : ∀ (x28 : NSA.Obj.El (Deck (Clock.q c) (HFin n))), @AlmostLE (Scale.R G) _ _ (Clock.d c) (@ravg G (HFin n) instHFiniteOfTestable _ (fun j => Rig.fee r (ieval W i) (Rig.spin r (merge W (Deck.write x28 (hval i) j)) F))) 0 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ qi2
      let q3 := Deck (Clock.q c) (HFin n)
      have q10 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi2)
      have q24 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)))
      have q29 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)))
      have q34 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)))
      have q47 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (HFin n) q1 :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) =>
        @Scale.Small.testable _ _ qi2 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q7 (plot_proof q7) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => q10) (plot_proof (fun
        (q9 : NSA.Obj.El q1.obj) => q10)) :); have q13 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => this) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q1.obj) => this) q13 :); have q45 := (fun (q15 : Probe)
        (q16 : NSA.Obj.El (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El (HFin n)) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Ray I)) (ieval W i) q15 :); have q20 := (Plot.app
        (@Rig.legal_fee G kx C I D X Z c r q15) q19 :); have q23 := (fun (q21 : NSA.Obj.El q15.obj) => @overlay._proof_1 G c I W (charge (Deck.write (q2 (ieval q16 q21)) (hval i) (q17 q21))) :); have q25 := (@legal_auto _ _ _ q24
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) q15 :); have q28 := (fun (q26 : NSA.Obj.El q15.obj) => @charge._proof_1 G c n (Deck.write (q2 (ieval q16 q26)) (hval i) (q17 q26)) :);
        have q30 := (@legal_auto _ _ _ q29 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) q15 :); have q33 := (fun
        (q31 : NSA.Obj.El q15.obj) => @Deck.write._proof_1 (HFin n) (Clock.q c) (q2 (ieval q16 q31)) (hval i) (q17 q31) :); have q35 := (@legal_auto _ _ _ q34 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (HFin n)) (hval i)) q15 :);
        have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q35 q18 :); have q37 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q15) (plot_id q15) :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q36
        (Plot.app (Plot.asLegal q4 q15) q37) :); have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.1.2 → Fin ρ.2) _ _ (fun i_1 => Deck.write (q2 (ieval q16 i_1)) (hval i) (q17 i_1)) q30
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q38) :); have q40 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.1.2 → ℕ) _ _ (fun i_1 => charge (Deck.write (q2 (ieval q16 i_1)) (hval i) (q17 i_1))) q25
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q39) :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Rays c I)) W q15 :); have q42 := (Transfer.Prog.plot_push _ (fun ρ =>
        Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q40 q41 :); have q43 := (@Plot.app _ _ _ _ _ _ _ _ (@Rig.legal_spin G kx C I D X Z c r q15) (fun i_1 => merge W (Deck.write (q2 (ieval q16 i_1)) (hval i) (q17 i_1)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q42) :); have q44 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q15 :); (Plot.app q20 (Plot.app q43 q44) :) :); have q46 := (@plot_fun q1 (fun i => NSA.Obj.El (HFin n)) (fun i x =>
        Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (HFin n)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 j => Rig.fee r (ieval W i) (Rig.spin r (merge W
        (Deck.write (q2 i_1) (hval i) j)) F)) q45 :); (Plot.app q14 q46 :)
      have q48 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun j => Rig.fee r
        (ieval W i) (Rig.spin r (merge W (Deck.write i_1 (hval i) j)) F)) q47
      have q49 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.q c)) q10
      have q50 := @instNonemptyElArr (HFin (Clock.q c)) _ this
      let q51 := HDist.measure (HDist.unif q3)
      have q52 := @HMeasure.slim_of_testable _ q51 qi1
      have q53 := @instModMassMeasure q3 G (HDist.unif q3)
      have q54 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q51) (fun i_1 => ravg fun j => Rig.fee r (ieval W i) (Rig.spin r (merge W (Deck.write i_1 (hval i) j)) F)) q48
      have q55 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q52) 0 rfl
      have q56 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q57 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q52 q53 _ (@instSupportSupp q3 q51)
      have q58 := @Scale.instIsStrictOrderedRingR G
      have q59 := @instDisplayRElRexpectOfNat _ G _ q52
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q54 q55 q56 q0)); intro b
  simp only [merge_write]
  exact temper_tick v L room e W pose b i hf

end OAI.NumberTheory.EllipticRank.SAM
