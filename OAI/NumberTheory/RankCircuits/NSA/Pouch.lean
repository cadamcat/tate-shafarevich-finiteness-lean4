-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Pocket

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth

lemma log_card_fun (I J : Obj.{0}) [HFinite I] [HFinite J] :
    hlog (hcard (I ⟶ᵢ J)) = hcard I * hlog (hcard J) := by
  have i : HFinite I := inferInstance
  have j : HFinite J := inferInstance
  (suffices q0 : ∀ (I : Type), Finite I → ∀ (J : Type), Finite J → Real.log (Nat.cast (Nat.card (I → J))) = Nat.cast (Nat.card I) * Real.log (Nat.cast (Nat.card J)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 : (Hy ℝ) := hnatCast (hcard (Arr I J))
      have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Arr I J))
      have q22 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard I)) (hlog (hnatCast (hcard J)))
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q41 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q39 := (fun (q7 : ShelfModel.Sample → Type)
        (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q38 := (fun
        (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) q14 (Rep.reidx q8 q10) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr I J) _ (fun i => q2 (q5.run (q10.run i)) → q7 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Arr I J)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Arr I J)) _ (fun i =>
        Nat.card (q2 (q5.run (q10.run i)) → q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q10.run i)) → q7
        (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q19) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q12) _ q20 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 I) _ q14 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q23 :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2
        (q5.run (q10.run i))))) (@Transfer.Prog.models_empty q10.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
        (Rep.reidx q8 q10) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q7 (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard J)) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hcard J)) _ (fun i => Nat.cast (Nat.card (q7 (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard J))) _ q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast (hcard J))) _ (fun i => Real.log (Nat.cast (Nat.card (q7 (q10.run i))))) q26 q32 :); have q34 := (Transfer.tr_eq _ _ (hlog q12) _ _ _ q21
        (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q33) :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 _ (q6 (q10.run q35)) _ (q11 q35) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q34 q36) :) :);
        (Transfer.dischargeProof _ _ _ j _ q9 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q39 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
      exact Transfer.doneClose _ _ q44); rename_i qc1 qc0; clear I J qc1 qc0 i j; intro I i J j)
  let := @Fintype.ofFinite _ i
  let := @Fintype.ofFinite _ j
  classical
  simp [Nat.card_eq_fintype_card, Real.log_pow]

lemma log_card_IPred (I : Obj.{0}) [HFinite I] :
    hlog (hcard (IPred I)) = hcard I * hlog 2 := by
  have i : HFinite I := inferInstance
  (suffices q0 : ∀ (I : Type), Finite I → Real.log (Nat.cast (Nat.card (I → Prop))) = Nat.cast (Nat.card I) * Real.log (Nat.cast (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := hcard (IPred I)
      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q18 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard I)) (hlog 2)
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q29 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
        Prop) q8 (@Transfer.tr_std q5.stage Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred I) _
        (fun i => q2 (q5.run i) → Prop) (@Transfer.Prog.models_empty q5.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (IPred I)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _
        (fun i => Nat.card (q2 (q5.run i) → Prop)) (@Transfer.Prog.models_empty q5.stage) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q13 :); have q15 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q7) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i) → Prop))) (@Transfer.Prog.models_empty q5.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q7)) _ q15 :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q8 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ (Nat.cast 2)) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q22 q24 :); have q26 := (Transfer.tr_eq _ _ (hlog (hnatCast q7)) _ _ _ q16 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q25) :); have q28 := (Transfer.finish _ _ q26 (fun
        (q27 : ShelfModel.Sample) => q0 _ (q6 q27)) :); (Transfer.doneBase q5.stage _ q28 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
      exact Transfer.doneClose _ _ q32); rename_i qc0; clear I qc0 i; intro I i)
  let := @Fintype.ofFinite _ i
  classical
  simp [Nat.card_eq_fintype_card, Real.log_pow]

lemma Scale.pocket_fun (G : Scale) [G.Pocket] (I J : Obj.{0}) [G.Small I] [HFinite J]
    (h : G.Mod (hlog (hcard J))) : Testable (I ⟶ᵢ J) := by
  have : HFinite I := G.small_hFinite _
  have l : hlog (hcard (I ⟶ᵢ J)) ≤ hlog horizonH := by
    rw [log_card_fun]
    have a : 0 ≤ hlog horizonH := by
      have p : 1 < horizonH := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := Tropic.Step.one q3
                                   have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 horizonH q4) (Tropic.fork q3 1 (fun h => q4) fun h => horizonH) }) 0
                                     (Tropic.Op.sub q3 horizonH q4) 7 rfl rfl
                                   have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 horizonH q4) (Tropic.fork q3 1 (fun h => q4) fun h => horizonH) }) 1 q4 7 rfl rfl
                                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q11 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) horizonH q4) (Iff.refl (¬Grow 2 horizonH 1)) (And.right horizon_inf)
                                   have q13 := Tropic.Lin.ofZero _ _ true horizonH _ (@Tropic.Lin.radd q3 _ _ _ q8 q4 _ q9 _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q3 _ q4))
                                   have q15 := fun (q1 : ¬1 < horizonH) => have q6 := (fun (q5 : ¬Tropic.Op.le q3 horizonH q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q4 _) q5) :); have q7 := (@Iff.mp _ (Tropic.Good q3 true true
                                     (Tropic.Op.sub q3 horizonH q4)) (Tropic.Op.leSub q3 horizonH q4) (Classical.byContradiction q6) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ q8 q7) :);
                                     (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 horizonH q4) (Tropic.fork q3 1 (fun h => q4) fun h => horizonH) }) true horizonH true (Tropic.Pack.spot
                                        (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0
                                        (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ horizon_inf)) :)
                                   exact Classical.byContradiction q15)
      (suffices q0 : ∀ (capture : ℝ), 1 < capture → 0 ≤ Real.log capture from (by
          set_option backward.isDefEq.respectTransparency false in
          have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q17 := (fun
            (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 horizonH q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
            have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 1 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage)
            (@Transfer.tr_std q7.stage ℝ 0) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
            have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 horizonH) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog horizonH) _ (fun i => Real.log (q2 (q7.run i))) q9 q11 :);
            have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 _ (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :);
            (Transfer.dischargeProof _ _ _ p _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
          exact Transfer.doneClose _ _ q19); clear p; intro capture p)
      exact (Real.log_pos p).le
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := hnatCast (hcard I) * hlog (hnatCast (hcard J))
     let q3 := hlog horizonH
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
     have q9 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast (hcard J)))
       (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) 0 (Tropic.Step.one q6) 13 rfl rfl
     have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
     have q12 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast
       (hcard J))) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) 5 (Tropic.Op.sub q6 q2 q3) 13 rfl rfl
     have q13 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast
       (hcard J))) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) 1 q3 13 rfl rfl
     have q14 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast
       (hcard J))) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) 4 q2 13 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q6 q2 q3)
     have q16 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
     have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q3 (Tropic.Step.one q6)) (@Iff.refl _) (@Pocket.gap' _ qi1)
     have q25 := fun (q22 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z _ _ _ _ q23 (Tropic.Step.sign_zero q6 q3 a q22)
     let q29 := Tropic.Step.two q6
     have q31 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast
       (hcard J))) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) 2 (hnatCast (hcard I)) 13 rfl rfl
     have q32 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast
       (hcard J))) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) 3 (hlog (hnatCast (hcard J))) 13 rfl rfl
     have q34 := Tropic.Mag.ofUnit q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast
       (hcard J))) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) (v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q10
     have q48 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast (hcard J)))
       (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))) 13 rfl rfl
     have q50 := fun (q1 : ¬q2 ≤ q3) => have q19 := (fun (q17 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 _ q17)) :);
       have q20 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q12 (Classical.byContradiction q19) :); have q27 := (fun (q11 : ¬Tropic.Promo q6 true q3 q2) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
       (@Tropic.Lin.ofNotPromo q6 _ q3 _ q2 _ q14 q11) (Tropic.Pack.spot (Nat.pow 13 5)) q20 :); (Tropic.Lin.finish q6
       ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard I))) (Tropic.fork q6 3 (fun h => hlog (hnatCast (hcard J))) (Tropic.fork q6 4 (fun h =>
       q2) fun h => Tropic.Op.sub q6 q2 q3)) }) true q3 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 5))))
       (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0 (@Tropic.checked q6 _ _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q30 := (Tropic.Step.cmp_link _ q29 _ _ q28
       (Tropic.Step.cmp_z _ _ _ _ q23) :); have q33 := (Tropic.Mag.ofMul _ _ _ _ q31 _ _ q32 _ _ q14 (@Eq.refl (Obj.El (fixed ℝ)) q2) q30 :); have q35 := (Tropic.Mag.ofUnit _ _ (v G) _ q33 :); have q39 := (fun
       (q36 : Tropic.Good q6 false false (hnatCast (hcard I))) => have q37 := (Tropic.Step.prod_left q6 (hnatCast (hcard I)) (hlog (hnatCast (hcard J))) q2 rfl q36 :); (Tropic.Step.cmp_link _ q29 _ _ q28
       (Tropic.Step.cmp_z _ _ _ _ q23) q37 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q9 (@Small.mod _ _ qi2) q39 (Tropic.Mag.rootMark q6 (v G)) :); have q44 := (fun (q41 : Tropic.Good q6 false false (hlog (hnatCast
       (hcard J)))) => have q42 := (Tropic.Step.prod_right q6 (hnatCast (hcard I)) (hlog (hnatCast (hcard J))) q2 rfl q41 :); (Tropic.Step.cmp_link _ q29 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q23) q42 :) :);
       have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q9 h q44 (Tropic.Mag.rootMark q6 (v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q6 _ _ q29 q3 _ q13 q2 _ q14 q28 (Tropic.Step.cmp_z _ _ _ _ q23)
       (@Tropic.Mag.twoMark q6 _)) :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) _ (Tropic.Mag.plus _ _ _ _ q40 _ q46) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q13 q23 q8 _ q47 q48 :);
       (Tropic.Mag.finish _ _ q49 :)
     exact Classical.byContradiction q50)
  have p : 0 < horizonH := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := fun (q1 : ¬0 < horizonH) => q1 (And.left horizon_inf)
                               exact Classical.byContradiction q2)
  have e : (hcard (I ⟶ᵢ J) : ℝˢ) ≤ horizonH := by
    (suffices q0 : ∀ (capture : ℝ), 0 < capture → ∀ (I J : Type), Real.log (Nat.cast (Nat.card (I → J))) ≤ Real.log capture → Nat.cast (Nat.card (I → J)) ≤ capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q13 := Arr I J
        let q14 : (Hy ℝ) := hnatCast (hcard q13)
        have q15 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q13)
        have q51 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q49 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 horizonH q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
          have q48 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
          (Rep.reidx q3 q7) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 horizonH) _ q25 :); have q46 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q7.stage I q9) => have q16 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ I _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q44 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q7.stage J q11) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ J _ q11 q16 q12 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _
          (fun i => q9 i → q11 i) (@Transfer.Prog.models_empty q7.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q13) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q13) _
          (fun i => Nat.card (q9 i → q11 i)) (@Transfer.Prog.models_empty q7.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q14 _ (fun i => Nat.cast (Nat.card (q9 i → q11 i)))
          (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q21) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q14) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hlog q14) _ (fun i => Real.log (Nat.cast (Nat.card (q9 i → q11 i)))) (@Transfer.Prog.models_empty q7.stage) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog horizonH) _ (fun i => Real.log (q2
          (q7.run i))) q24 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q43 := (fun (q29 : Reidx q7.stage) (q30 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (Nat.card (q9 (q29.run i) → q11
          (q29.run i)))) ≤ Real.log (q2 (q7.run (q29.run i)))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q9 (q29.run i)) (@Transfer.Prog.models_empty q29.stage)
          (Rep.reidx q10 q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q11 (q29.run i)) q31 (Rep.reidx q12 q29) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q9 (q29.run i) → q11 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) q33 :);
          have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q13) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q13) _ (fun i => Nat.card (q9 (q29.run i) → q11 (q29.run i)))
          (@Transfer.Prog.models_empty q29.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q14 _ (fun i => Nat.cast (Nat.card (q9 (q29.run i) → q11 (q29.run i)))) (@Transfer.Prog.models_empty q29.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q36) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ (fun i => q2 (q7.run (q29.run i))) q37 (Rep.reidx (Rep.reidx q3 q7) q29) :);
          have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ (q8 (q29.run q40)) _ _ (q30 q40) :); (Transfer.doneBase q29.stage _
          (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeProof _ _ _ l _ q28 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q7.stage (Type 1) Type) q46 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q49 :)
        exact Transfer.doneClose _ _ q51); rename_i qc1 qc0; clear I J qc1 qc0 h this l p; intro capture p I J l)
    by_contra! g
    exact (Real.log_lt_log p g).not_ge l
  rw [testable_iff_card]; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast (hcard (Arr I J))
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => horizonH)
                             fun h => Tropic.Op.sub q5 q2 horizonH)) }) 0 q6 9 rfl rfl
                           have q10 := Tropic.Mag.ofUnit _ _ horizonH _ (Tropic.Mag.ofOne _ _ _ q9)
                           have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => horizonH)
                             fun h => Tropic.Op.sub q5 q2 horizonH)) }) 2 (Tropic.Step.cost q5 horizonH) 9 rfl rfl
                           have q12 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rootMark q5 horizonH)
                           have q14 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) horizonH
                           have q16 := fun (q13 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) q14 (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q13)
                           let q17 := Tropic.Step.two q5
                           have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q5 horizonH) q16 (Tropic.Mag.twoMark q5 horizonH)
                           have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => horizonH)
                             fun h => Tropic.Op.sub q5 q2 horizonH)) }) 3 horizonH 9 rfl rfl
                           have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => horizonH)
                             fun h => Tropic.Op.sub q5 q2 horizonH)) }) 4 (Tropic.Op.sub q5 q2 horizonH) 9 rfl rfl
                           have q22 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 horizonH)) (Tropic.Op.leSub q5 q2 horizonH) e
                           have q30 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => horizonH)
                             fun h => Tropic.Op.sub q5 q2 horizonH)) }) 1 q2 9 rfl rfl
                           have q33 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => horizonH)
                             fun h => Tropic.Op.sub q5 q2 horizonH)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                           have q35 := fun (q1 : ¬Grow horizonH q2 1) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Arr I J))) q25 :);
                             (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q26 :) :); have q29 := (fun (q19 : ¬Tropic.Cmp q5 q17 q2 horizonH) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl)
                             (@Tropic.Op.subRow q5 q2 _))) _ q23 :); (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH)
                             (Tropic.fork q5 3 (fun h => horizonH) fun h => Tropic.Op.sub q5 q2 horizonH)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q24 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q27 :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q20 (Classical.byContradiction q29)
                             (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q12) _ (Tropic.Mag.plus _ _ _ _ q18 _ q31) :);
                             have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q30 q1 q8 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                           exact Classical.byContradiction q35)

end OAI.NumberTheory.RankCircuits.NSA
