-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.REval

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth HMeasure

/-!
# Sums and cardinality at a scale
-/

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

namespace Scale

theorem small_of_card_le [HFinite I] [G.Small J] (h : hcard I ≤ hcard J) : G.Small I := by
  have : (hcard I : ℝˢ) ≤ hcard J := by (suffices q0 : ∀ {I : Type u} {J : Type v}, Nat.card I ≤ Nat.card J → LE.le (α := ℝ) (Nat.cast (Nat.card I)) (Nat.cast (Nat.card J)) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                              (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                              (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q25 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) =>
                                              have q9 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (hcard._proof_1 J) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q4 i)) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                              ρ.1.2 ≤ ρ.2) _ _ q11 :); have q24 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q13.run i)) ≤ Nat.card (q4 (q13.run i))) => have q15 := (Transfer.Prog.models_push _
                                              (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 I) _
                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ I q2 q3 q13))) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2
                                              (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q4 (q13.run i)))
                                              (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 J) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q13.stage)
                                              (@Rep.reidx q1 _ _ J q4 q5 q13))) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard J)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                              ℝ) (fixed ℝ) _ (hnatCast (hcard J)) _ (fun i => Nat.cast (Nat.card (q4 (q13.run i)))) q17 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :);
                                              have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q14 q22)) :); (Transfer.doneBase q13.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q24 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q27 :)
                                            exact Transfer.doneClose _ _ q29); rename_i qc1 qc0; clear I J small_of_card_le qc1 qc0 h; intro I J h); exact_mod_cast h
  exact ⟨inferInstance, by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            let q2 : (Hy ℝ) := hnatCast (hcard I)
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                            let q10 := Tropic.Op.sub q5 q2 (hnatCast (hcard J))
                            let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard J)) fun h => q10) }
                            have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (hcard J)) 7 rfl rfl
                            have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast (hcard J))) this
                            have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
                            have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                            have q27 := fun (q1 : ¬Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard I)) q17 :); (Tropic.Step.cmp_z q5
                              (v G) q2 q6 q1 q18 :) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (hcard J))) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                              (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                              (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true
                              (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0
                              (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) :);
                              have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@small_mod _ _ qi1) q22 (Tropic.Mag.rootMark q5 (v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
                            exact Classical.byContradiction q27)⟩

theorem small_of_injection [G.Small J] (f : I ⟶ᵢ J)
    (hf : ∀ x y, f x = f y → x = y) : G.Small I := by
  have hj := G.small_hFinite J
  have : HFinite I := by
    (suffices q0 : ∀ {J : Type v}, Finite J → ∀ {I : Type u} (f : I → J), (∀ (x y : I), f x = f y → x = y) → Finite I from (by
        set_option backward.isDefEq.respectTransparency false in
        have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q47 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u + 1)) (Type u) :);
          have q46 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q5.stage I q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
          have q45 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → q8 (q13.run i) → q2 (q5.run (q13.run i))) (q15 : Rep q13.stage f q14) => have q36 := (fun (q16 : Obj.El I) (q17 : Reidx q13.stage)
          (q18 : (i : ShelfModel.Sample) → q8 (q13.run (q17.run i))) (q19 : Rep q17.stage q16 q18) => have q34 := (fun (q20 : Obj.El I) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q8 (q13.run (q17.run (q21.run i))))
          (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q13.run (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q9 q13) q17) q21) :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i =>
          q2 (q5.run (q13.run (q17.run (q21.run i))))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ f _ (fun i => q14 (q17.run (q21.run i))) q26 (@Rep.reidx _ _ _ f _
          (@Rep.reidx _ _ _ f q14 q15 q17) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ (fun i => q18 (q21.run i)) q27 (Rep.reidx q19 q21) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I J f q16) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q20 _ q22 q27 q23 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J f q20) _ q30 :);
          have q32 := (Transfer.tr_eq _ _ (ieval f q16) (ieval f q20) _ _ q29 q31 :); have q33 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q19 q21) q23 :); (Transfer.tr_arrow _ _ _ _ q32 q33 :) :); (Transfer.tr_all _ _ (fun y =>
          ieval f q16 = ieval f y → q16 = y) (fun i y => q14 (q17.run i) (q18 i) = q14 (q17.run i) y → q18 i = y) (Rep.reidx (Rep.reidx q9 q13) q17) q34 :) :); have q37 := (Transfer.tr_all _ _ (fun x =>
          ∀ (y : Obj.El I), ieval f x = ieval f y → x = y) (fun i x => ∀ (y : q8 (q13.run i)), q14 i x = q14 i y → x = y) (Rep.reidx q9 q13) q36 :); have q44 := (fun (q38 : Reidx q13.stage) (q39 : ∀ (i : ShelfModel.Sample) (x y : q8
          (q13.run (q38.run i))), q14 (q38.run i) x = q14 (q38.run i) y → x = y) => have q40 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q9 q13) q38))) :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q6 (q13.run (q38.run q41))) _ (q39 q41) :); (Transfer.doneBase q38.stage _
          (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeProof _ _ _ hf _ q37 q44 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q12 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q46 :) :);
          (Transfer.dischargeProof _ _ _ hj _ q4 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q48 :)
        exact Transfer.doneClose _ _ q50); rename_i qc0; clear I J small_of_injection qc0 f hf hj; intro J hj I f hf)
    exact Finite.of_injective f (fun _ _ => hf _ _)
  exact small_of_card_le (J:=J) (by
    (suffices q0 : ∀ {J : Type v}, Finite J → ∀ {I : Type u} (f : I → J), (∀ (x y : I), f x = f y → x = y) → Nat.card I ≤ Nat.card J from (by
        set_option backward.isDefEq.respectTransparency false in
        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u + 1)) (Type u) :);
          have q52 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q5.stage I q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q5.run i)) q10 (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
          have q51 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → q8 (q13.run i) → q2 (q5.run (q13.run i))) (q15 : Rep q13.stage f q14) => have q36 := (fun (q16 : Obj.El I) (q17 : Reidx q13.stage)
          (q18 : (i : ShelfModel.Sample) → q8 (q13.run (q17.run i))) (q19 : Rep q17.stage q16 q18) => have q34 := (fun (q20 : Obj.El I) (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q8 (q13.run (q17.run (q21.run i))))
          (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q13.run (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q9 q13) q17) q21) :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i =>
          q2 (q5.run (q13.run (q17.run (q21.run i))))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ f _ (fun i => q14 (q17.run (q21.run i))) q26 (@Rep.reidx _ _ _ f _
          (@Rep.reidx _ _ _ f q14 q15 q17) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ (fun i => q18 (q21.run i)) q27 (Rep.reidx q19 q21) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I J f q16) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q20 _ q22 q27 q23 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J f q20) _ q30 :);
          have q32 := (Transfer.tr_eq _ _ (ieval f q16) (ieval f q20) _ _ q29 q31 :); have q33 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q19 q21) q23 :); (Transfer.tr_arrow _ _ _ _ q32 q33 :) :); (Transfer.tr_all _ _ (fun y =>
          ieval f q16 = ieval f y → q16 = y) (fun i y => q14 (q17.run i) (q18 i) = q14 (q17.run i) y → q18 i = y) (Rep.reidx (Rep.reidx q9 q13) q17) q34 :) :); have q37 := (Transfer.tr_all _ _ (fun x =>
          ∀ (y : Obj.El I), ieval f x = ieval f y → x = y) (fun i x => ∀ (y : q8 (q13.run i)), q14 i x = q14 i y → x = y) (Rep.reidx q9 q13) q36 :); have q50 := (fun (q38 : Reidx q13.stage) (q39 : ∀ (i : ShelfModel.Sample) (x y : q8
          (q13.run (q38.run i))), q14 (q38.run i) x = q14 (q38.run i) y → x = y) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q13.run (q38.run i)))
          (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q9 q13) q38) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard I) _ (fun i => Nat.card (q8 (q13.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q5.run
          (q13.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q38) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q2 (q5.run (q13.run (q38.run i))))) q42 q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :);
          have q48 := (fun (q47 : ShelfModel.Sample) => q0 (q6 (q13.run (q38.run q47))) _ (q39 q47) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.dischargeProof _ _ _ hf _ q37 q50 :) :);
          (Transfer.discharge _ _ (Arr I J) _ _ q12 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q52 :) :); (Transfer.dischargeProof _ _ _ hj _ q4 q53 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q54 :)
        exact Transfer.doneClose _ _ q56); rename_i qc0; clear I J small_of_injection qc0 f hf hj this; intro J hj I f hf)
    exact Nat.card_le_card_of_injective f (fun _ _ => hf _ _))

instance [G.Small I] (p : IPred I) : G.Small (ISub p) :=
  small_of_injection (J:=I) (opack ival) (by (suffices q0 : ∀ {I : Type u} (p : I → Prop) (x y : Subtype p), (fun x => x.val) x = (fun x => x.val) y → x = y from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                   (GermKit.U.standard (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                   Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q53 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                                   (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i))
                                                   (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q8 q10 q9 :);
                                                   have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :); have q48 := (fun (q13 : Obj.El (ISub p)) (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Subtype (q8
                                                   (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q14.run i)))
                                                   (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q8 (q14.run i)) q17
                                                   (Rep.reidx q9 q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q18 :); have q46 := (fun (q20 : Obj.El (ISub p)) (q21 : Reidx q14.stage)
                                                   (q22 : (i : ShelfModel.Sample) → Subtype (q8 (q14.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                   (Type u)) _ I _ (fun i => q2 (q7.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q21) :);
                                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q8 (q14.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q9 q14) q21) :);
                                                   have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub p) _ (fun i =>
                                                   Subtype (q8 (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
                                                   q2 (q7.run (q14.run (q21.run i)))) q27 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q21) :); have q38 := (fun (q29 : Obj.El (ISub p)) (q30 : Reidx q21.stage)
                                                   (q31 : (i : ShelfModel.Sample) → Subtype (q8 (q14.run (q21.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                   (Rep.reidx q3 q7) q14) q21) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q14.run (q21.run (q30.run i)))))
                                                   (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q8 (q14.run (q21.run (q30.run i)))) q34 (Rep.reidx
                                                   (Rep.reidx (Rep.reidx q9 q14) q21) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ q29 _ q31 q35 q32 :); (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@ival._proof_1 I p q29) _ q36 :) :); have q39 := (@opack_rep q21.stage (ISub p) I ival (fun i => Subtype (q8 (q14.run (q21.run i)))) (fun i => q2 (q7.run (q14.run (q21.run i))))
                                                   (fun i x => x.val) q26 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q21) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub p) I) _ (opack ival) _
                                                   (fun i x => x.val) q28 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ISub p) _ q13 _ (fun i => q15 (q21.run i)) q40 (Rep.reidx q16 q21) :);
                                                   have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ISub p) I (opack ival) q13) _ q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ISub p) I
                                                   (opack ival) q20) _ (@Transfer.Prog.models_push _ _ _ _ _ q20 _ q22 q40 q23) :); have q44 := (Transfer.tr_eq _ _ (ieval (opack ival) q13) (ieval (opack ival) q20) _ _ q42 q43 :);
                                                   have q45 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q16 q21) q23 :); (Transfer.tr_arrow _ _ _ _ q44 q45 :) :); (@Transfer.tr_all q14.stage (ISub p) (fun i => Subtype (q8 (q14.run i)))
                                                   (fun y => ieval (opack ival) q13 = ieval (opack ival) y → q13 = y) (fun i y => (q15 i).val = y.val → q15 i = y) q19 q46 :) :); have q49 := (@Transfer.tr_all q7.stage (ISub p) (fun i =>
                                                   Subtype (q8 i)) (fun x => ∀ (y : Obj.El (ISub p)), ieval (opack ival) x = ieval (opack ival) y → x = y) (fun i x => ∀ (y : Subtype (q8 i)), x.val = y.val → x = y) q12 q48 :);
                                                   have q51 := (fun (q50 : ShelfModel.Sample) => @q0 (q2 (q7.run q50)) (q8 q50) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.discharge _ _
                                                   (IPred I) _ _ q6 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q54 :)
                                                 exact Transfer.doneClose _ _ q56); rename_i qc0; clear I instSmallISub qc0 p; intro I p); exact fun _ _ => Subtype.ext)

instance [G.Small I] [G.Small J] : G.Small (I ×ᵢ J) := by
  have := G.small_hFinite I
  have := G.small_hFinite J
  refine ⟨inferInstance,?_⟩
  have : (hcard (I ×ᵢ J) : ℝˢ) = hcard I * (hcard J : ℝˢ) := by (suffices q0 : ∀ {I : Type u} {J : Type v}, Nat.cast (Nat.card (I × J)) = HMul.hMul (α := ℝ) (Nat.cast (Nat.card I)) (Nat.cast (Nat.card J)) from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (ProdObj I J))
                                                                    have q13 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard I)) (hnatCast (hcard J))
                                                                    have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Type u) (GermKit.U.standard (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q7 :);
                                                                      have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q14 :);
                                                                      have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                      (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q16 :); have q27 := (fun (q4 : ShelfModel.Sample → Type v)
                                                                      (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _
                                                                      (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ProdObj I J) _ (fun i =>
                                                                      q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj I J)) _ q10 :);
                                                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ProdObj I J)) _ (fun i => Nat.card (q2 i × q4 i)) (@Transfer.Prog.models_empty q1) q11 :);
                                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i =>
                                                                      Nat.card (q4 i)) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard J)) _ q20 :);
                                                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard J)) _ (fun i => Nat.cast (Nat.card (q4 i))) q17 q21 :); have q23 := (Transfer.tr_eq _ _
                                                                      (hnatCast (hcard (ProdObj I J))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) :); have q25 := (fun
                                                                      (q24 : ShelfModel.Sample) => @q0 (q2 q24) (q4 q24) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                      (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q29 :)
                                                                    exact Transfer.doneClose _ _ q31); rename_i qc2 qc1 qc0; clear I J instSmallProdObj qc2 qc1 qc0 this; intro I J); simp
  rw [this]; exact (G.small_mod I).mul (G.small_mod J)


instance (α : Type u) [Finite α] : G.Small (fixed α) := by
  refine ⟨inferInstance,?_⟩
  have : (hcard (fixed α) : ℝˢ) = std (Nat.card α : ℝ) := by (suffices q0 : Eq (α := ℝ) (Nat.cast (Nat.card α)) (Nat.cast (Nat.card α)) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have q1 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (fixed α))
                                                                 have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                 have q3 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                                                 have q4 := Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (fixed α) _ (fun i => α) q2 q3
                                                                 have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed α)) _ q4
                                                                 have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed α)) _ (fun i => Nat.card α) q2 q5
                                                                 have q7 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (Nat.card α))
                                                                 have q8 := Transfer.tr_eq _ _ (hnatCast (hcard (fixed α))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) q7
                                                                 exact Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0))); rfl
  rw [this]; (set_option backward.isDefEq.respectTransparency false in
              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
              let q4 := Tropic.Step.one q3
              have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std (Nat.cast (Nat.card α)) }) 0 q4 5 rfl rfl
              have q8 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std (Nat.cast (Nat.card α)) }) 1 (std (Nat.cast (Nat.card α))) 5 rfl rfl
              have q10 := Tropic.checked q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std (Nat.cast (Nat.card α)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
              have q12 := fun (q1 : ¬Mod G (std (Nat.cast (Nat.card α)))) => have q5 := (Tropic.Step.cmp_z q3 (v G) (std (Nat.cast (Nat.card α))) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Tropic.Step.two q3) (std (Nat.cast
                (Nat.card α))) q4 (@And.left _ _ (@trop_std _)) q5 :); have q9 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q8 _ _ q7 (@And.left _ _ (@trop_std _)) q5 (Tropic.Mag.twoMark q3 (v G)) :);
                have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q9 q10 :); (Tropic.Mag.finish _ _ q11 :)
              exact Classical.byContradiction q12)

theorem Small.mono {H : Scale} (h : G.Small I) (e : G ≤ H) : H.Small I :=
  ⟨h.finite,h.mod.mono e⟩

theorem small_hFin {n : ℕˢ} (h : G.Mod n) : G.Small (HFin n) :=
  ⟨inferInstance,by simpa⟩

class Light (G : Scale) (s : HFinset I) : Prop where
  bound : G.Mod (HFinset.card s)

theorem light_mod (G : Scale) (s : HFinset I) [G.Light s] : G.Mod (HFinset.card s) :=
  Light.bound

instance [G.Small I] (s : HFinset I) : G.Light s := by
  have := G.small_hFinite I
  have h := HFinset.card_le s
  have : (HFinset.card s : ℝˢ) ≤ hcard I := by (suffices q0 : ∀ {I : Type u} (s : Finset I), Finset.card s ≤ Nat.card I → LE.le (α := ℝ) (Nat.cast (Finset.card s)) (Nat.cast (Nat.card I)) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q16 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
                                                   have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset
                                                     (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i))
                                                     (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :);
                                                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I s) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i =>
                                                     Finset.card (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q7 :); have q12 := (Transfer.Prog.models_push _
                                                     (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q4.run i))) q10 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q26 := (fun
                                                     (q14 : Reidx q4.stage) (q15 : ∀ (i : ShelfModel.Sample), Finset.card (q5 (q14.run i)) ≤ Nat.card (q2 (q4.run (q14.run i)))) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@HFinset.card._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q14.stage)
                                                     (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q14)) (@Rep.reidx _ _ _ s q5 q6 q14)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i =>
                                                     Finset.card (q5 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i =>
                                                     Nat.cast (Finset.card (q5 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q18) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q4.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 I) _
                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q14))) :);
                                                     have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
                                                     (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q14.run i))))) q19 q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :);
                                                     have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 _ (q15 q24)) :); (Transfer.doneBase q14.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q26 :) :);
                                                     (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q27 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q29 :)
                                                   exact Transfer.doneClose _ _ q31); rename_i qc0; clear I instLightOfSmall qc0 s this h; intro I s h); exact_mod_cast h
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 _
             let q2 : (Hy ℝ) := hnatCast (HFinset.card s)
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             let q10 := Tropic.Op.sub q5 q2 (hnatCast (hcard I))
             let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard I)) fun h => q10) }
             have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (hcard I)) 7 rfl rfl
             have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast (hcard I))) this
             have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
             have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
             have q27 := fun (q1 : ¬Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card s)) q17 :); (Tropic.Step.cmp_z q5 (v G) q2 q6 q1 q18 :) :);
               have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (hcard I))) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9)
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
               (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
               (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
               (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@small_mod _ _ qi1) q22 (Tropic.Mag.rootMark q5 (v G)) :);
               have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :);
               have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
             exact Classical.byContradiction q27)⟩

instance (s : HFinset I) [G.Light s] : G.ModMass (count s) :=
  ⟨by rw [mass_count]; exact G.light_mod _⟩

instance (priority := low) light_small (G : Scale) (s : HFinset I) [G.Light s] : G.Small (ISub (HFinset.pred s)) :=
  ⟨inferInstance,by rw [HFinset.hcard_sub]; exact G.light_mod s⟩


theorem light_of_subset {s t : HFinset I} [G.Light t] (h : s ⊆ t) : G.Light s := by
  have e : (HFinset.card s : ℝˢ) ≤ HFinset.card t := by
    (suffices q0 : ∀ {I : Type u} {s t : Finset I}, (∀ ⦃i : I⦄, i ∈ s → i ∈ t) → LE.le (α := ℝ) (Nat.cast (Finset.card s)) (Nat.cast (Finset.card t)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q25 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
        have q29 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card t)
        have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q37 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q21 := (fun (q10 : Obj.El I) (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2
          (q4.run (q7.run (q11.run i)))) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q11.run i))))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q11.run i))) q14 (Rep.reidx
          (Rep.reidx q6 q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q18 q13 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q19 :); (Transfer.tr_arrow _ _ _ _ q17 q20 :) :); have q22 := (Transfer.tr_all _ _ (fun ⦃i⦄ => i ∈ s → i ∈ t) (fun i ⦃i_1⦄ => i_1 ∈ q5 (q7.run i) → i_1 ∈ q8 i) (Rep.reidx (Rep.reidx q3 q4) q7) q21 :);
          have q36 := (fun (q23 : Reidx q7.stage) (q24 : ∀ (i : ShelfModel.Sample) ⦃i_1 : q2 (q4.run (q7.run (q23.run i)))⦄, i_1 ∈ q5 (q7.run (q23.run i)) → i_1 ∈ q8 (q23.run i)) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q4) q7) q23))
          (@Rep.reidx _ _ _ s _ (Rep.reidx q6 q7) q23)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card (q5 (q7.run (q23.run i))))
          (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i => Nat.cast (Finset.card (q5 (q7.run (q23.run i)))))
          (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q4) q7) q23)) (@Rep.reidx _ _ _ t q8 q9 q23)) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card t) _ (fun i => Finset.card (q8 (q23.run i))) (@Transfer.Prog.models_empty q23.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast (HFinset.card t)) _ (fun i => Nat.cast (Finset.card (q8 (q23.run i)))) q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q31) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :);
          have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => q0 (q24 q34)) :); (Transfer.doneBase q23.stage _ q35 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q36 :) :); (Transfer.discharge _ _ (HFinset I) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q37 :) :); (Transfer.discharge _ _ (HFinset I) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q41 :)
        exact Transfer.doneClose _ _ q43); rename_i qc0; clear I light_of_subset s t qc0 h; intro I s t h)
    exact Nat.cast_le.mpr (Finset.card_le_card h)
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1
             let q2 : (Hy ℝ) := hnatCast (HFinset.card s)
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             let q10 : (Hy ℝ) := hnatCast (HFinset.card t)
             let q11 := Tropic.Op.sub q5 q2 q10
             let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q11) }
             have q14 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q10) e
             have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 3 q11 7 rfl rfl) q14
             have q26 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
             have q28 := fun (q1 : ¬Mod G q2) => have q20 := (fun (q18 : Tropic.Good q5 true true q2) => have q19 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card s)) q18 :); (Tropic.Step.cmp_z q5 (v G) q2 q6 q1 q19 :) :);
               have q22 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q10) => have q13 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) q9 :); have q16 := (Tropic.Lin.plus _ _ _ _
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
               (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q10))) _ q16 :); (Tropic.Lin.finish q5 q12 true q2 true
               (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0 (@Tropic.checked q5 q12 _ 7 rfl rfl) q20 :) :);
               have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) _ _
               (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) (@light_mod _ _ _ qi1) q23 (Tropic.Mag.rootMark q5 (v G)) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _
               (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :)
             exact Classical.byContradiction q28)⟩

instance (i : I) (s : HFinset I) [G.Light s] : G.Light (insert i s) := by
  have e : (HFinset.card (insert i s) : ℝˢ) ≤ HFinset.card s + 1 := by
    (suffices q0 : ∀ {x7 : Type u}, ∀ (x8 : x7), ∀ (x9 : Finset x7), @LE.le ℝ _ (@Nat.cast ℝ _ (@Finset.card x7 (@insert x7 (Finset x7) (@Finset.instInsert x7 (fun a b => Classical.propDecidable (a = b))) x8 x9))) (Nat.cast
       (Finset.card x9) + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := insert i s
        have q11 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q10)
        have q20 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (HFinset.card s)) 1
        have q21 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
          have q33 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage s q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
          (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q5 (q7.run i)) q12 (Rep.reidx q6 q7) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ q8 q13 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instInsertEl._proof_1 I i s) _ q14 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ q10 _ (fun (x23 : ShelfModel.Sample) => @insert (q2 (q4.run (q7.run x23))) (Finset (q2 (q4.run (q7.run x23)))) (@Finset.instInsert (q2 (q4.run
          (q7.run x23))) (fun a b => Classical.propDecidable (a = b))) (q5 (q7.run x23)) (q8 x23)) q12 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q10) _ q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q10) _ (fun (x25 : ShelfModel.Sample) => @Finset.card (q2 (q4.run (q7.run x25))) (@insert (q2 (q4.run (q7.run x25))) (Finset (q2 (q4.run (q7.run x25)))) (@Finset.instInsert (q2 (q4.run
          (q7.run x25))) (fun a b => Classical.propDecidable (a = b))) (q5 (q7.run x25)) (q8 x25))) (@Transfer.Prog.models_empty q7.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
          (HFinset.card q10)) _ (fun (x26 : ShelfModel.Sample) => @Nat.cast ℝ _ (@Finset.card (q2 (q4.run (q7.run x26))) (@insert (q2 (q4.run (q7.run x26))) (Finset (q2 (q4.run (q7.run x26)))) (@Finset.instInsert (q2 (q4.run (q7.run x26)))
          (fun a b => Classical.propDecidable (a = b))) (q5 (q7.run x26)) (q8 x26)))) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset I) _ s _ q8 q12 q9 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I s) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card
          (q8 i)) (@Transfer.Prog.models_empty q7.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i => Nat.cast (Finset.card (q8 i))) (@Transfer.Prog.models_empty q7.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q7.stage ℝ 1) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast (HFinset.card s) + 1) _ (fun i => Nat.cast (Finset.card (q8 i)) + 1) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q26) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
          have q31 := (fun (q29 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q29))) (q5 (q7.run q29)) (q8 q29) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q28 q31) :) :); (Transfer.discharge _ _ (HFinset I) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q33 :) :); (Transfer.discharge _ _ _ _ _ q3 q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q36 :)
        exact Transfer.doneClose _ _ q38); rename_i qc0; clear I instLightInsertElHFinset i s qc0; intro I i s)
    classical
    exact_mod_cast Finset.card_insert_le ..
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1
             let q2 : (Hy ℝ) := hnatCast (HFinset.card (insert i s))
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             let q10 := Tropic.Step.two q5
             let q11 : (Hy ℝ) := hnatCast (HFinset.card s) + 1
             let q12 := Tropic.Op.sub q5 q2 q11
             let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card s)) (Tropic.fork q5 3 (fun h => q11) fun h => q12)) }
             have q14 := Tropic.spot_intro q5 q13 2 (hnatCast (HFinset.card s)) 11 rfl rfl
             have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
             have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q11)
             have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
             have q23 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 q11) e
             have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q23
             have q34 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
             have q36 := fun (q1 : ¬Mod G q2) => have q20 := (fun (q18 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q13 _ _ q6 _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q2 _
               (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q18 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
               (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q13 _ 11 rfl rfl)) :); have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q20 :); have q22 := (Tropic.Lin.plus q5 q13 true q2
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
               (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q21 :); have q28 := (fun
               (q26 : Tropic.Good q5 true true q2) => have q27 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (insert i s))) q26 :); (Tropic.Step.cmp_z q5 (v G) q2 q6 q1 q27 :) :); have q30 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2
               (hnatCast (HFinset.card s))) => have q25 := (Tropic.Lin.plus q5 q13 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q9) (Tropic.Pack.swap (Tropic.Pack.spot
               (Nat.pow 11 4))) q24 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
               (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
               (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (@light_mod _ _ _ qi1) q31 (Tropic.Mag.rootMark q5 (v G)) :);
               have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ q14 (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :);
               have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
             exact Classical.byContradiction q36)⟩

instance : G.Light (∅ : HFinset I) := by
  have e : (HFinset.card (∅ : HFinset I) : ℝˢ) = 0 := by (suffices q0 : ∀ {x4 : Type u}, @Eq ℝ (@Nat.cast ℝ _ (@Finset.card x4 ∅)) 0 from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q4 := HFinset.card.{u} (I := I) ∅
                                                             have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                               (GermKit.U.standard (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q5 :);
                                                               have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q5 q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (@HFinset.card._proof_1 I ∅) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => Finset.card.{u} (α := q2 i) ∅)
                                                               (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q11 := (Transfer.tr_eq _ _
                                                               (hnatCast q4) _ _ _ q10 (@Transfer.tr_std q1 ℝ 0) :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q14 :)
                                                             exact Transfer.doneClose _ _ q16); clear I instLightEmptyCollectionElHFinset; intro I); simp
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
             have q5 := fun (q2 : ¬Tropic.Cmp q4 (v G) (hnatCast (HFinset.card.{u} (I := I) ∅)) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 e
             have q6 := fun (q1 : ¬Mod G (hnatCast (HFinset.card.{u} (I := I) ∅))) => q1 (Classical.byContradiction q5)
             exact Classical.byContradiction q6)⟩

instance (i : I) : G.Light ({i} : HFinset I) := by
  have e : (HFinset.card ({i} : HFinset I) : ℝˢ) = 1 := by (suffices q0 : ∀ {x5 : Type u}, ∀ (x6 : x5), @Eq ℝ (Nat.cast (Finset.card {x6})) 1 from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q7 : (Obj.El (HFinset I)) := {i}
                                                               have q8 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q7)
                                                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q19 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                                 (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q9 q6 :);
                                                                 have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I i) _ q10 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u)
                                                                 (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q7 (fun i => ⟨PUnit.unit, q2
                                                                 (q4.run i)⟩) (fun i => {q5 i}) q9 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q7) _ q12 :); have q14 := (Transfer.Prog.models_push _
                                                                 (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q7) _ (fun i => Finset.card {q5 i}) (@Transfer.Prog.models_empty q4.stage) q13 :); have q15 := (Transfer.tr_eq _ _ (hnatCast
                                                                 (HFinset.card q7)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) (@Transfer.tr_std q4.stage ℝ 1) :); have q17 := (fun (q16 : ShelfModel.Sample) => @q0 (q2 (q4.run q16))
                                                                 (q5 q16) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.discharge _ _ _ _ _ q3 q19 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q20 :)
                                                               exact Transfer.doneClose _ _ q22); clear I instLightSingletonElHFinset i; intro I i); simp
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Hy ℝ) := hnatCast (HFinset.card {i})
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
             have q11 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) e)
             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
             have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
             have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
             have q24 := fun (q1 : ¬Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card {i})) q15 :); (Tropic.Step.cmp_z q5 (v G) q2 q6 q1 q16 :) :);
               have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _
               (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1
               (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0
               (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :);
               have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
             exact Classical.byContradiction q24)⟩

instance (s : HFinset I) [t : Testable (ISub (HFinset.pred s))] : SlimSupport (count s) :=
  ⟨by unfold SupportObj; rwa [supp_count]⟩

abbrev sumOn (s : HFinset I) [G.Light s] (f : I → G.R) : G.R := reval (count s) f

abbrev sum [G.Small I] (f : I → G.R) : G.R :=
  letI := G.small_hFinite I
  sumOn (HFinset.univ I) f


section

theorem legal_sumOn :
    Legal (fun (K : Obj.{u}) (s : HFinset K) [G.Light s] => sumOn (G:=G) s) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_reval (Plot.app
                                                                                    (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                                                    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.count ρ.2) (Transfer.Prog.plot_push
                                                                                    ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u) (legal_auto Transfer.Prog.empty J_3) (Plot.app
                                                                                    (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                                                    (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3

theorem legal_sum :
    Legal (fun (K : Obj.{u}) [G.Small K] => sum (G:=G) (I:=K)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q14 := Space.witness (internalSpace Dyn)
                                                                      let q15 := Space.hom (internalSpace Dyn) q14
                                                                      have q27 := small_hFinite G
                                                                      let q37 := Space.hom q15 q14
                                                                      exact fun (q1 : Probe) => have q39 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{u}) (q5 : Plot q4) => have q36 := (fun
                                                                        (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : Obj.El q6.obj), Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q34 := (fun (q10 : Probe) (q11 : Obj.El
                                                                        (Arr q10.obj q6.obj)) (q12 : (j : Obj.El q10.obj) → Obj.El (q4 (ieval q7 (ieval q11 j))) → R G) (q13 : Plot q12) => have q16 := (Plot.app
                                                                        (@legal_ieval_const q10.obj q6.obj q11 q10) (plot_id q10) :); have q17 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q10) q16 :); have q18 := (Plot.app
                                                                        (@legal_sumOn G q10) (Plot.app (Plot.asLegal q5 q10) q17) :); have q21 := (fun (q19 : Obj.El q10.obj) => @HFinset.univ._proof_2 _ (@small_hFinite _ _ (q8
                                                                        (ieval q11 q19))) :); have q23 := (fun (q22 : Obj.El q10.obj) => @small_hFinite _ _ (q8 (ieval q11 q22)) :); have q24 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                        (Option Unit))) Transfer.Prog.empty q10 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Type u) q24 (Plot.app (Plot.asLegal q5 q10) q17) :);
                                                                        have q26 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q23 q25 :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q18 (fun (i : Obj.El q10.obj) =>
                                                                        @HFinset.univ (q4 (ieval q7 (ieval q11 i))) (q27 (q4 (ieval q7 (ieval q11 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q26) :); have q32 := (fun
                                                                        (q29 : Obj.El q10.obj) => have q30 := (@small_hFinite _ _ (q8 (ieval q11 q29)) :); (@instLightOfSmall _ _ (q8 (ieval q11 q29)) (@HFinset.univ (q4 (ieval q7
                                                                        (ieval q11 q29))) q30) :) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q28 q32 (@plot_proof q10 _ q32) :); (Plot.app q33 q13 :) :); (@plot_fun q6 (fun i => Obj.El (q4
                                                                        (ieval q7 i)) → R G) (fun i x => R G) q15 q14 (fun i => instLawForallHom) (fun i x => instLawRWitnessInternalSpaceDyn G) (fun (i : Obj.El q6.obj) => fun (f : Obj.El (q4
                                                                        (ieval q7 i)) → R G) => @sumOn (q4 (ieval q7 i)) G (@HFinset.univ (q4 (ieval q7 i)) (q27 (q4 (ieval q7 i)))) _ f) q34 :) :); (@plot_fun q2 (fun i => Small G (q4 i))
                                                                        (fun i x => (Obj.El (q4 i) → R G) → R G) (trivialSpace Unit) q37 (fun i => instLawTrivialSpaceUnit (Small G (q4 i))) (fun i x => instLawForallHom) (fun i [Small G
                                                                        (q4 i)] => sum) q36 :) :); (@plot_fun q1 (fun i => Obj) (fun i x => [Small G x] → (Obj.El x → R G) → R G) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q37)
                                                                                                      (fun i => instLawElInternalSpaceDyn (GermKit.U.standard (Type u))) (fun i x => instLawForallHom) (fun i K [Small G K] => sum) q39 :))

end

section

variable (s : HFinset I) [G.Light s] {f g : I → G.R}

theorem sumOn_const (c : G.R) :
    sumOn s (fun _ => c) = G.res (HFinset.card s) * c := by
  rw [sumOn,reval_const,mass_count]

theorem sumOn_add (hf : Legal f) (hg : Legal g) :
    sumOn s (fun i => f i + g i) = sumOn s f + sumOn s g :=
  reval_add _ hf hg

theorem sumOn_sub (hf : Legal f) (hg : Legal g) :
    sumOn s (fun i => f i - g i) = sumOn s f - sumOn s g :=
  reval_sub _ hf hg

theorem sumOn_mul (c : G.R) (hf : Legal f) :
    sumOn s (fun i => c * f i) = c * sumOn s f :=
  reval_mul _ _ hf

theorem sumOn_mono (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ s, f i ≤ g i) :
    sumOn s f ≤ sumOn s g :=
  reval_mono_on _ hf hg (by simpa)


theorem sumOn_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ s, f i = g i) :
    sumOn s f = sumOn s g :=
  reval_congr _ hf hg (by simpa)

theorem sumOn_nonneg (hf : Legal f) (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ sumOn s f := by
  rw [← reval_zero (count s)]
  exact sumOn_mono _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) hf h

theorem sumOn_approx {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i ∈ s, g i =ₐ[G.v] (f i).val) :
    hsumOn s g =ₐ[G.v] (sumOn s f).val :=
  reval_approx_on _ hg (by simpa)

theorem sumOn_res {g : I → ℝˢ} (hg : Legal g) (h : ∀ i ∈ s, G.Mod (g i)) :
    sumOn s (fun i => G.res (g i)) = G.res (hsumOn s g) :=
  reval_res_on _ hg (by simpa)

theorem sumOn_insert {i : I} (hi : i ∉ s) (hf : Legal f) :
    sumOn (insert i s) f = f i + sumOn s f := by
  obtain ⟨a,h⟩ := hf.approxRes_on (count (insert i s))
  rw [supp_count] at h
  have e : hsumOn (insert i s) a = a i + hsumOn s a := by
    (suffices q0 : ∀ {x12 : Type u}, ∀ (x13 : Finset x12), ∀ {x14 : x12}, (x14 ∉ x13) → ∀ (x16 : x12 → ℝ), @Eq ℝ (@FMeasure.eval x12 (@FMeasure.count x12 (@insert x12 (Finset x12) (@Finset.instInsert x12 (fun a b => Classical.propDecidable
       (a = b))) x14 x13)) (fun x => x16 x)) (x16 x14 + (FMeasure.count x13).eval fun x => x16 x) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q22 := Arr I (fixed ℝ)
        let q23 := count (insert i s)
        let q24 := opackOn (HFinset.pred (supp q23)) (ieval a)
        have q46 := @instAddHy._proof_1 ℝ Real.instAdd (ieval a i) (hsumOn s (ieval a))
        let q49 := opackOn (HFinset.pred (supp (count s))) (ieval a)
        have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q64 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q62 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
          (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q60 := (fun (q14 : Reidx q7.stage)
          (q15 : ∀ (i : ShelfModel.Sample), q8 (q14.run i) ∉ q5 (q7.run (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q16
          (@Transfer.tr_std q14.stage Type ℝ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q59 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run
          (q19.run i)))) → ℝ) (q21 : Rep q19.stage a q20) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q19 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
          (fun i => q2 (q4.run (q7.run (q14.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q8 (q14.run (q19.run i))) q26 (Rep.reidx
          (Rep.reidx q9 q14) q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q14.run (q19.run i)))) q27 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q19) :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instInsertEl._proof_1 I i s) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (insert i s) _ (fun (x42 : ShelfModel.Sample) => @insert
          (q2 (q4.run (q7.run (q14.run (q19.run x42))))) (Finset (q2 (q4.run (q7.run (q14.run (q19.run x42)))))) (@Finset.instInsert (q2 (q4.run (q7.run (q14.run (q19.run x42))))) (fun a b => Classical.propDecidable (a = b))) (q8 (q14.run
          (q19.run x42))) (q5 (q7.run (q14.run (q19.run x42))))) q26 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I (insert i s)) _ q30 :); have q32 := (@Transfer.Prog.models_push q19.stage
          ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q23 (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run
          (q19.run i))))⟩) (fun (x44 : ShelfModel.Sample) => @FMeasure.count (q2 (q4.run (q7.run (q14.run (q19.run x44))))) (@insert (q2 (q4.run (q7.run (q14.run (q19.run x44))))) (Finset (q2 (q4.run (q7.run (q14.run (q19.run x44))))))
          (@Finset.instInsert (q2 (q4.run (q7.run (q14.run (q19.run x44))))) (fun a b => Classical.propDecidable (a = b))) (q8 (q14.run (q19.run x44))) (q5 (q7.run (q14.run (q19.run x44)))))) q26 q31 :); have q42 := (fun (q33 : Obj.El I)
          (q34 : Reidx q19.stage) (q35 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q19.run (q34.run i)))))) (q36 : Rep q34.stage q33 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
          (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q19.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ I _ q25 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q37 (@Transfer.tr_std q34.stage Type ℝ) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ a _ (fun i => q20 (q34.run i)) q38 (Rep.reidx q21 q34) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q33 _ q35 q39 q36 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) a q33) _ q40 :) :); have q43 := (opackOn_rep _ _ (ieval a) _ _ _ q25
          (@Transfer.tr_std q19.stage Type ℝ) q42 (HFinset.pred (supp q23)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q22 _ q24 _ (fun i x => q20 i x) q32 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (@eval._proof_1 I q23 q24) _ q44 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) a i) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ (@Transfer.Prog.models_push _ _ _ q22 _ a _ q20
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q26 (@Transfer.tr_std q19.stage Type ℝ)) q21) (Rep.reidx (Rep.reidx q9 q14) q19)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval a i) _ (fun i => q20 i (q8
          (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q47 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q26 (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q7) q14) q19)) :); have q51 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
          (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q19.run i))))⟩) (fun i => FMeasure.count (q5 (q7.run (q14.run (q19.run i))))) q26 q50 :); have q52 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ℝ) q22 _ q49 _ (fun i x => q20 i x) q51 (@opackOn_rep _ I _ _ _ _ _ q25 (@Transfer.tr_std q19.stage Type ℝ) q42 _) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I (count s) q49) _ q52 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsumOn s (ieval a)) _ (fun i => (FMeasure.count (q5 (q7.run (q14.run (q19.run i))))).eval fun x => q20 i x) q48 q53 :); have q55 := (Transfer.tr_eq _ _ (hsumOn
          (insert i s) (ieval a)) _ _ _ q45 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q54) :); have q57 := (fun (q56 : ShelfModel.Sample) => q0 _ (q15 (q19.run q56)) (q20 q56) :); (Transfer.doneBase q19.stage _
          (Transfer.finish _ _ q55 q57) :) :); (Transfer.discharge _ _ q22 _ _ q18 q59 :) :); (Transfer.dischargeProof _ _ _ hi _ (Transfer.tr_not _ _ q13) q60 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q62 :) :);
          (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q64 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q66 :)
        exact Transfer.doneClose _ _ q68); rename_i qc0; clear I s qc0 f sumOn_insert i hi hf a h; intro I s i hi a)
    classical
    simpa only [FMeasure.eval_count] using Finset.sum_insert (f:=a) hi
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instLightInsertElHFinset _ _ i _ qi1
   let q3 := sumOn (insert i s) f
   let q4 := f i + sumOn s f
   have q6 := fun (q5 : Probe) => @legal_ieval_const I (fixed ℝ) a q5
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q10 := hsumOn (insert i s) (ieval a)
   let q11 := R.val q3
   let q12 := q10 - q11
   have q13 := @Iff.mp _ (¬Tropic.Cmp q8 (v G) q9 q12) (@Iff.refl _) (@sumOn_approx _ _ _ q2 _ _ q6 h)
   let q15 := Tropic.Step.two q8
   let q16 := R.val (f i) + R.val (sumOn s f)
   let q17 := Tropic.Op.sub q8 q11 q16
   let q18 := ieval a i + hsumOn s (ieval a)
   let q19 := Tropic.Op.sub q8 q10 q18
   let q20 := ieval a i - R.val (f i)
   let q21 := hsumOn s (ieval a) - R.val (sumOn s f)
   let q22 : (Tropic.Basis q8) := { base := 27, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => q9) fun h => q17)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => R.val (f i)) fun h =>
                                      R.val (sumOn s f)) (Tropic.fork q8 5 (fun h => q16) fun h => q11))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => ieval a i) (Tropic.fork q8 8 (fun h => hsumOn s (ieval a)) fun h => q18))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q10) (Tropic.fork q8 12 (fun h => q20) fun h => q21))) }
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 2 q17 27 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 q16 27 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q11 27 rfl rfl) (Tropic.Op.subRow q8 q11 q16)
   have q24 := Tropic.spot_intro q8 q22 7 (ieval a i) 27 rfl rfl
   have q25 := Tropic.spot_intro q8 q22 8 (hsumOn s (ieval a)) 27 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ (Tropic.spot_intro q8 q22 9 q18 27 rfl rfl) (@Eq.refl (Hy ℝ) q18)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 _ 27 rfl rfl) q16 _ (@Tropic.spot_intro q8 _ 5 q16 27 rfl rfl) rfl)) _ q27
   have q29 := Tropic.spot_intro q8 q22 4 (R.val (sumOn s f)) 27 rfl rfl
   have q30 := Tropic.Op.subRow q8 (hsumOn s (ieval a)) (R.val (sumOn s f))
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 13 q21 27 rfl rfl) _ _ q29 _ _ q25 q30
   have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q12 _ (@Tropic.spot_intro q8 q22 0 q12 27 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 6 q11 27 rfl rfl) q10 _
     (@Tropic.spot_intro q8 q22 11 q10 27 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q22 _ (@Tropic.Lin.radd q8 q22 q19 _ (@Tropic.spot_intro q8 q22 10 q19 27 rfl rfl) q18 _ (Tropic.spot_intro q8 q22 9 q18 27 rfl rfl) q10 _
     (@Tropic.spot_intro q8 q22 11 q10 27 rfl rfl) (@Tropic.Op.subRow q8 q10 q18)) _ (@Tropic.Lin.radd q8 q22 q20 _ (@Tropic.spot_intro q8 q22 12 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 3 _ 27 rfl rfl) _ _ q24
     (@Tropic.Op.subRow q8 _ _))) _ q32
   have q34 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q33)
   have q35 := @Iff.mp _ (Tropic.Good q8 false false q19) (Tropic.Op.eqSub q8 q10 q18) e
   have q36 := Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q8 q22 10 q19 27 rfl rfl) q35
   have q37 := Tropic.Lin.plus q8 q22 false q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) q34 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10))) q36
   have q39 := @congrArg _ (Prop → Prop) _ _ Or (@eq_self (Obj.El I) i)
   have q40 := Eq.trans (congrFun' q39 (i ∈ s)) (true_or (i ∈ s))
   have q41 := Eq.trans (propext (@HFinset.mem_insert I s i i)) q40
   have q42 := @Iff.mp _ (¬Tropic.Cmp q8 (v G) q9 q20) (@Iff.refl _) (h _ (of_eq_true q41))
   have q54 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q63 := fun (q59 : Obj.El I) (q60 : q59 ∈ s) => have q61 := (@congrArg _ Prop _ _ (Or (q59 = i)) (eq_true q60) :); have q62 := (Eq.trans (propext (@HFinset.mem_insert I s q59 i)) (Eq.trans q61 (or_true (q59 = i))) :);
     (h _ (of_eq_true q62) :)
   have q64 := @Iff.mp _ (¬Tropic.Cmp q8 (v G) q9 q21) (@Iff.refl _) (@sumOn_approx _ _ _ qi1 _ _ q6 q63)
   have q75 := fun (q1 : ¬q3 = q4) => have q45 := (fun (q43 : Tropic.Good q8 false false q17) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 q11 q16) q43)) :); have q48 := (fun (q47 : q11 = R.val q4) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q3 q4) q47) :); have q49 := (Tropic.Op.impApp _ _ (@R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun (q46 : ¬Tropic.Cmp q8 (v G) q9 q17) => @Iff.mp _ (¬¬Grow (v G) 1 (q11 - R.val q4))
     (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q9 27 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q17 27 rfl rfl) (Classical.byContradiction q51)
     (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rootMark q8 (v G)) :); have q56 := (fun (q38 : Tropic.Cmp q8 q15 q17 q20) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q17 27 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 12 q20 27 rfl rfl) q38 q45 (Tropic.Mag.twoMark q8 (v G)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q20 27 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q9 27 rfl rfl) q42
     (Tropic.Step.cmp_link _ _ _ _ q38 q45) _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall q8 q22 false q17 true q20 (Tropic.Pack.spot (Nat.pow 27 12))
     (Tropic.spot_intro q8 q22 12 q20 27 rfl rfl) q56 :); have q66 := (fun (q58 : Tropic.Cmp q8 q15 q17 q21) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 13 q21 27 rfl rfl) _ _
     (Tropic.spot_intro q8 q22 1 q9 27 rfl rfl) q64 (Tropic.Step.cmp_link _ _ _ _ q58 q45) _ (@Tropic.Mag.plus q8 q22 _ _ q52 _ (@Tropic.Mag.weak q8 q22 _ q15 q17 _ (Tropic.spot_intro q8 q22 2 q17 27 rfl rfl) q21 _
     (Tropic.spot_intro q8 q22 13 q21 27 rfl rfl) q58 q45 (Tropic.Mag.twoMark q8 (v G)))) (@Tropic.checked q8 q22 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall q8 q22 false q17 true q21
     (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q8 q22 13 q21 27 rfl rfl) q66 :); have q72 := (fun (q14 : ¬Tropic.Cmp q8 q15 q17 q12) => have q68 := (Tropic.Lin.ofSmall q8 q22 false q17 false q12 (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.spot_intro q8 q22 0 q12 27 rfl rfl) q14 :); have q69 := (Tropic.Lin.plus q8 q22 false q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q67 (Tropic.Pack.spot (Nat.pow 27 0)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q57 _ q69 :); (Tropic.Lin.finish q8 q22 false q17 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q8 _ 2 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
     (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q70) 0 (@Tropic.checked q8 q22 _ 27 rfl rfl) q45 :) :);
     have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q45 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q13 q73 _
     (@Tropic.Mag.plus q8 q22 _ _ q52 _ (@Tropic.Mag.weak q8 q22 _ q15 q17 _ (Tropic.spot_intro q8 q22 2 q17 27 rfl rfl) q12 _ (Tropic.spot_intro q8 q22 0 q12 27 rfl rfl) (Classical.byContradiction q72) q45 (Tropic.Mag.twoMark q8 (v G))))
     (@Tropic.checked q8 q22 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)


theorem sumOn_empty (hf : Legal f) : sumOn ∅ f = 0 := by
  rw [sumOn_congr _ hf (g:=fun _ => 0) (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J)
      (fun i hi => (show False from (by (suffices q0 : ∀ {I : Type u} (i : I), Membership.mem (γ := Finset I) ∅ i → False from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                              (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                              (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                              (HFinset I) _ ∅ _ (fun i => ∅) q7 q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                              ρ.2 ∈ ρ.1.2) _ _ q10 :); have q16 := (fun (q12 : Reidx q4.stage) (q13 : ∀ (i : ShelfModel.Sample), Membership.mem (γ := Finset (q2 (q4.run (q12.run i)))) ∅ (q5 (q12.run i))) =>
                                              have q15 := (Transfer.finish _ _ (@Transfer.tr_const q12.stage False) (fun (q14 : ShelfModel.Sample) => q0 _ (q13 q14)) :); (Transfer.doneBase q12.stage _ q15 :) :);
                                              (Transfer.dischargeProof _ _ _ hi _ q11 q16 :) :); (Transfer.discharge _ _ _ _ _ q3 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q18 :)
                                            exact Transfer.doneClose _ _ q20); clear I f sumOn_empty hf i hi; intro I i hi); simp at hi)).elim)]
  exact reval_zero _

open Classical in
theorem sumOn_spike {i : I} (hi : i ∈ s) (c : G.R) :
    sumOn s (fun j => if i = j then c else 0) = c := by
  have h := sumOn_approx s
    (g:=fun j => if i = j then c.val else 0) (by exact fun I_1 => @plot_fun I_1 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                   instLawElInternalSpaceDyn (fixed ℝ)) (fun i_1 j => if i = j then ↑c else 0) fun J r x a => @plot_ite J (fun i => Obj.El (fixed ℝ)) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn
                                                   (fixed ℝ)) (fun i_1 => i = x i_1) (fun i_1 => propDecidable (i = x i_1)) (fun i => ↑c) (fun i => 0) (@Plot.app J (fun i => Obj.El I) (fun i x => Prop) (internalSpace Dyn) (internalSpace
                                                   (fixed Prop)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPropInternalSpaceFixed) (fun i_1 y => i = y) (@Plot.app J (fun i => Obj.El I) (fun i x => Obj.El I → Prop)
                                                   (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace (fixed Prop))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i x y => x = y) (@Plot.app J
                                                   (fun i => Obj) (fun i x => Obj.El x → Obj.El x → Prop) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace (fixed Prop)))) (fun i =>
                                                   instLawElInternalSpaceDyn (GermKit.U.standard (Type u))) (fun i x => instLawForallHom) (fun x A x_1 y => x_1 = y) (legal_internal_eq J) (fun i => I) (@legal_auto (Obj.El (GermKit.U.standard
                                                   (Type u))) (internalSpace Dyn) (instLawElInternalSpaceDyn (GermKit.U.standard (Type u))) (instAllLegalEl (GermKit.U.standard (Type u))) I J)) (fun i_1 => i) (@legal_auto (Obj.El I)
                                                   (internalSpace Dyn) (instLawElInternalSpaceDyn I) (instAllLegalEl I) i J)) x a) (@legal_auto (Obj.El (fixed ℝ)) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed ℝ)) (instAllLegalEl
                                                   (fixed ℝ)) (↑c) J) (@legal_auto (Obj.El (fixed ℝ)) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed ℝ)) (instAllLegalEl (fixed ℝ)) 0 J))
    (f:=fun j => if i = j then c else 0) (fun j _ => by
      by_cases hij : i = j <;> simp only [hij,if_true,if_false] <;> (first
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => R.val c - R.val c) fun h => R.val c }) 0 (R.val c - R.val c) 5 rfl rfl
                                                                        have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => R.val c - R.val c) fun h => R.val c }) 1 (R.val c) 5 rfl rfl
                                                                        have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.subRow q3 (R.val c) (R.val c))
                                                                        have q7 := Tropic.Lin.ofZero _ _ false (R.val c - R.val c) _ (Tropic.Lin.rzNeg _ _ _ q6)
                                                                        let q9 := Tropic.Step.one q3
                                                                        have q13 := fun (q11 : Tropic.Good q3 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                                        have q16 := fun (q1 : ¬AlmostEq (v G) (R.val c) (R.val c)) => have q10 := (fun (q8 : ¬Tropic.Cmp q3 (v G) q9 (R.val c - R.val c)) => q1 (@Iff.mpr _ _
                                                                          (@Iff.refl _) q8) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q10) q13 :);
                                                                          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                                                        exact byContradiction q16)
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                                        have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                                                          (@R.val G 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)) 5 rfl rfl
                                                                        have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                                                          (@R.val G 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                                        have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                                        have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)) _ q7
                                                                        let q10 := Tropic.Step.one q3
                                                                        have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                                        have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (v G) 0 (@R.val G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (v G) q10 (@HSub.hSub (Obj.El
                                                                          (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _
                                                                          (byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                                        exact byContradiction q17)))
  have e : hsumOn s (fun j => if i = j then c.val else 0) = c.val := by
    (suffices q0 : ∀ {I : Type u} (s : Finset I) {i : I}, i ∈ s → ∀ (capture : ℝ), ((FMeasure.count s).eval fun j => if i = j then capture else 0) = capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q18 := opackOn (HFinset.pred (supp (count s))) fun j => if i = j then R.val c else 0
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q47 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q45 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
          (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q44 := (fun (q14 : Reidx q7.stage)
          (q15 : ∀ (i : ShelfModel.Sample), q8 (q14.run i) ∈ q5 (q7.run (q14.run i))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q19
          (@Rep.reidx _ _ _ s _ (Rep.reidx q6 q7) q14)) :); have q21 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
          (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run i)))⟩) (fun i => FMeasure.count (q5 (q7.run (q14.run i)))) q19 q20 :); have q42 := (fun
          (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q14.stage (R.val c) q16) => have q34 := (fun (q22 : Obj.El I) (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q23.run i)))))
          (q25 : Rep q23.stage q22 q24) => have q26 := (@ite_internal (fixed ℝ) (i = q22) (propDecidable (i = q22)) (R.val c) 0 :); have q27 := (@icond._proof_1 (fixed ℝ) (truthData (i = q22)) (R.val c) 0 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type ℝ) :); have q29 := (Transfer.rep_truthData _ _
          (@Transfer.tr_eq _ I _ i q22 _ q24 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q8 q9 q14) q23) q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (i = q22)) _ (fun i => q8 (q14.run
          (q23.run i)) = q24 i) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ (R.val c) _ (fun i => q16 (q23.run i)) q30 (Rep.reidx q17 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (fixed ℝ) _ 0 _ (fun i => 0) q31 (@Transfer.tr_std q23.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q26 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q32) :) :); have q35 := (opackOn_rep _ _ (fun j => if i = j then R.val c else 0) _ _
          (fun i j => if q8 (q14.run i) = j then q16 i else 0) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) (@Transfer.tr_std q14.stage Type ℝ) q34 (HFinset.pred (supp (count s))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q18 _ (fun i j => if q8 (q14.run i) = j then q16 i else 0) q21 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I (count s) q18) _ q36 :); have q38 := (Transfer.tr_eq _ _
          (hsumOn s fun j => if i = j then R.val c else 0) _ _ _ q37 q17 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _ (q15 q39) (q16 q39) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q38 q40) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℝ) q42 :) :); (Transfer.dischargeProof _ _ _ hi _ q13 q44 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q45 :) :); (Transfer.discharge _ _
          (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q47 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q49 :)
        exact Transfer.doneClose _ _ q51); rename_i qc0; clear I s qc0 sumOn_spike i hi h; intro I s i hi capture); simp [hi]
  rw [e] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := sumOn s fun j => if i = j then c else 0
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := R.val q2
   let q7 := Tropic.Op.sub q5 q6 (R.val c)
   let q8 := R.val c - q6
   let q9 := Tropic.Step.one q5
   let q10 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => R.val c) fun h => q6)) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 (R.val c) 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q6 9 rfl rfl) (Tropic.Op.subRow q5 q6 (R.val c))
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 (R.val c) 9 rfl rfl) (Tropic.Op.subRow q5 (R.val c) q6)
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q12)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q9 q8) (@Iff.refl _) h
   have q31 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
   have q33 := fun (q1 : ¬q2 = c) => have q18 := (fun (q16 : Tropic.Good q5 false false q7) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 c) (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 q6 _) q16)) :); have q20 := (fun (q3 : ¬Tropic.Cmp q5
     (Tropic.Step.two q5) q7 q8) => have q14 := (Tropic.Lin.ofSmall q5 q10 false q7 false q8 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q5 q10 0 q8 9 rfl rfl) q3 :); have q15 := (Tropic.Lin.plus q5 q10 false q7 (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Lin.ofZero _ _ false q7 _ q13) (Tropic.Pack.spot (Nat.pow 9 0)) q14 :);
     (Tropic.Lin.finish q5 q10 false q7 true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro q5 _ 2 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q15 0 (@Tropic.checked q5 q10 _ 9 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q20) q18 :); have q24 := (fun
     (q23 : q6 = R.val c) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 c) q23) :); have q25 := (Tropic.Op.impApp _ _ (@R.gap G q2 c) (Iff.mpr (@Iff.refl _) q24) :); have q27 := (fun (q22 : ¬Tropic.Cmp q5 (v G) q9 q7) => @Iff.mp _ (¬¬Grow (v G) 1
     (q6 - R.val c)) (@Iff.refl _) q25 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q7 9 rfl rfl) (byContradiction q27)
     (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q5 (v G)) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 q8 9 rfl rfl) (byContradiction q20) q18
     (Tropic.Mag.twoMark q5 (v G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q9 9 rfl rfl) q28 q21 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :);
     (Tropic.Mag.finish _ _ q32 :)
   exact byContradiction q33)

theorem single_le_sumOn (hf : Legal f) (h : ∀ i ∈ s, 0 ≤ f i) {i : I} (hi : i ∈ s) :
    f i ≤ sumOn s f := by
  rw [← sumOn_spike s hi (f i)]
  apply sumOn_mono _ (by exact fun I_1 => plot_fun (α := fun i => Obj.El I) (β := fun i x => R G) fun J r x a => @plot_ite _ (fun i => R G) _ _ (fun i_1 => i = x i_1) (fun i_1 => Classical.propDecidable (i = x i_1)) _ _ (Plot.app
                           (α := fun i => Obj.El I) (β := fun i x => Prop) (f := fun i_1 y => i = y) (Plot.app (α := fun i => Obj.El I) (β := fun i x => Obj.El I → Prop) (f := fun i x y => x = y) (Plot.app (α := fun i => Obj)
                           (β := fun i x => Obj.El x → Obj.El x → Prop) (f := fun x A x_1 y => x_1 = y) (legal_internal_eq J) (legal_auto I J)) (legal_auto i J)) a) (legal_auto (f i) J) (legal_auto 0 J)) hf
  intro j hj; split
  · exact le_of_eq (congrArg _ ‹_›)
  · exact h j hj


theorem sumOn_lt (hf : Legal f) (hg : Legal g)
    (h : ∀ i ∈ s, f i ≤ g i) (e : ∃ i ∈ s, f i < g i) :
    sumOn s f < sumOn s g := by
  obtain ⟨i,hi,hlt⟩ := e
  rw [← sub_pos, ← sumOn_sub s hg hf]
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (single_le_sumOn _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_sub J) (Plot.app (hg J) a)) (Plot.app (hf J) a))
    (fun i hi => sub_nonneg.mpr (h i hi)) hi)

end

section

variable [G.Small I] {f g : I → G.R}

theorem sum_const (c : G.R) :
    sum (fun _ : I => c) = G.res (hcard I) * c := by
  have := G.small_hFinite I
  simpa only [HFinset.card_univ] using sumOn_const (HFinset.univ I) c

theorem sum_add (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i + g i) = sum f + sum g :=
  sumOn_add _ hf hg

theorem sum_sub (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i - g i) = sum f - sum g :=
  sumOn_sub _ hf hg

theorem sum_mul (c : G.R) (hf : Legal f) :
    sum (fun i => c * f i) = c * sum f :=
  sumOn_mul _ _ hf

theorem sum_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    sum f ≤ sum g :=
  sumOn_mono _ hf hg (fun i _ => h i)

theorem sum_nonneg (hf : Legal f) (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f :=
  sumOn_nonneg _ hf (fun i _ => h i)


open Classical in
theorem sum_spike (i : I) (c : G.R) :
    sum (fun j => if i = j then c else 0) = c :=
  let _ := G.small_hFinite I
  sumOn_spike _ (HFinset.mem_univ i) c

theorem single_le_sum (hf : Legal f) (h : ∀ i, 0 ≤ f i) (i : I) : f i ≤ sum f :=
  let _ := G.small_hFinite I
  single_le_sumOn _ hf (fun i _ => h i) (HFinset.mem_univ _)

theorem sum_lt (hf : Legal f) (hg : Legal g)
    (h : ∀ i, f i ≤ g i) (e : ∃ i, f i < g i) :
    sum f < sum g :=
  let _ := G.small_hFinite I
  sumOn_lt _ hf hg (fun i _ => h i)
    (let ⟨i,hi⟩ := e; ⟨i,HFinset.mem_univ _,hi⟩)

theorem sum_approx [HFinite I] {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    hsum g =ₐ[G.v] (sum f).val :=
  sumOn_approx _ hg fun i _ => h i

theorem sum_res [HFinite I] {g : I → ℝˢ} (hg : Legal g) (h : ∀ i, G.Mod (g i)) :
    sum (fun i => G.res (g i)) = G.res (hsum g) :=
  sumOn_res _ hg fun i _ => h i

end
end Scale
end OAI.NumberTheory.RankCircuits.NSA
