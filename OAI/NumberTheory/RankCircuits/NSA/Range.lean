-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {G : Scale} {f : ℕˢ → G.R} {n : ℕˢ}

private theorem test (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    Testable (HFin (n+1)) := by
  rw [testable_iff_card, hcard_hFin, show ((n+1:ℕˢ):ℝˢ) = n+1 by (suffices q0 : ∀ {x3 : ℕ}, @Eq ℝ (@Nat.cast ℝ _ (@HAdd.hAdd ℕ ℕ ℕ _ x3 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Nat.cast x3 + 1) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     have q9 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
                                                                     have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4
                                                                       (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _
                                                                       (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hnatCast._proof_1 ℝ Real.instNatCast (n + 1)) _ q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q4 :);
                                                                       have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :);
                                                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℝ 1) :); have q13 := (Transfer.tr_eq _ _ (hnatCast
                                                                       (n + 1)) _ _ _ q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14)) :);
                                                                       (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                                                                     exact Transfer.doneClose _ _ q18); clear n test hn; intro n); norm_cast]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast n + 1
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Step.two q5
   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 2 (hnatCast n) 7 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 0 q6 7 rfl rfl
   have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 1 q2 7 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
   have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Grow horizonH q2 1) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16
     (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast n)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
     (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21)
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 hn q22 (Tropic.Mag.rootMark q5 horizonH) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11
     (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

theorem Legal.maxNat (hf : Legal f) (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    ∃ i ≤ n, ∀ j ≤ n, f j ≤ f i := by
  have := test hn
  have : Nonempty (HFin (n+1)) := by (suffices q0 : ∀ {x7 : ℕ}, @Nonempty (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x7 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                           have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1)
                                           (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin (n + 1)) _ q8) (fun
                                           (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                         exact Transfer.doneClose _ _ q13); clear n maxNat hn this; intro n); infer_instance
  obtain ⟨i,hi⟩ := Legal.exists_max (f := fun i : HFin (n+1) => f (hval i)) (by exact fun I => plot_fun fun J r x a => Plot.app (hf J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J) ‹Plot x›)))
  refine ⟨hval i,by (suffices q0 : ∀ {x10 : ℕ}, ∀ (x11 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x10 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), x11.val ≤ x10 from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q7 := n + 1
                        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q25 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i) + 1)) (q12 : Rep q10.stage i q11) =>
                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                          (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q10.stage ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q14 :); have q16 := (Transfer.Prog.models_push _
                          (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run i) + 1) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ q11 q16 q12 :);
                          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11 i).val)
                          (@Transfer.Prog.models_empty q10.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run i)) q19 (Rep.reidx q3 q10) :); have q21 := (Transfer.Prog.tr_readProp _
                          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 (q10.run q22)) (q11 q22) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.discharge _ _
                          (HFin q7) _ _ q9 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                        exact Transfer.doneClose _ _ q28); rename_i qc0; clear n maxNat hn qc0 this i hi; intro n i); omega,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k : HFin (n+1), j = hval k := by
    (suffices q0 : ∀ (x12 : ℕ), ∀ {x13 : ℕ}, (x12 ≤ x13) → @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x13 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun k => x12 = k.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q14 := n + 1
        have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q31 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
          have q30 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat n 1) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q4 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q26 := (fun (q17 : Obj.El (HFin q14)) (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q18.run i)) + 1))
          (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
          (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q5 q9) q18)) (@Transfer.tr_std _ ℕ _)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q4 (q9.run (q18.run i)) + 1)
          (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q14) _ q17 _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q14 q17) _ q23 :);
          (Transfer.tr_eq _ _ _ (hval q17) _ _ (Rep.reidx (Rep.reidx q3 q9) q18) q24 :) :); have q27 := (Transfer.tr_ex (HFin q14) _ (fun k => j = hval k) (fun i k => q2 (q9.run i) = k.val) q16 q26 :); have q29 := (Transfer.finish _ _ q27
          (fun (q28 : ShelfModel.Sample) => q0 _ (q10 q28)) :); (Transfer.doneBase q9.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ hj _ q8 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
        exact Transfer.doneClose _ _ q35); rename_i qc0; clear n maxNat hn qc0 this i hi j hj; intro j n hj); exact ⟨⟨j,by omega⟩,rfl⟩
  exact hi k

theorem Legal.liftNat (hf : Legal f) (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    ∃ g : ℕˢ ⟶ᵢ ℝˢ, (∀ i, G.Mod (g i)) ∧ (∀ i, G.res (g i) = f (min i n)) := by
  have := test hn

  obtain ⟨g,hg,e⟩ := Legal.liftRes (f := fun i : HFin (n+1) => f (hval i)) (by exact fun I => plot_fun fun J r x a => Plot.app (hf J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J) ‹Plot x›)))
  obtain ⟨v,hv⟩ : ∃ v : ℕˢ ⟶ᵢ ℝˢ,
      ∀ i, ∃ j : HFin (n+1), hval j = min i n ∧ v i = g j := by
    (suffices q0 : ∀ {x10 : ℕ}, ∀ (x11 : (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x10 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → ℝ), ∃ (v : ℕ → ℝ), ∀ (i : ℕ), ∃ (j : Fin (x10 + OfNat.ofNat (nat_lit 1))), j.val = min i x10 ∧ v i = x11 j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := n + 1
        let q10 := HFin q7
        let q21 := Arr (fixed ℕ) (fixed ℝ)
        have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q11 (@Transfer.tr_std q1 Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q66 := (fun (q14 : Reidx q1)
          (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i) + 1) → ℝ) (q16 : Rep q14.stage g q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type ℕ) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q17
          (@Transfer.tr_std q14.stage Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q61 := (fun (q20 : Obj.El q21) (q22 : Reidx q14.stage) (q23 : ShelfModel.Sample → ℕ → ℝ)
          (q24 : Rep q22.stage q20 q23) => have q58 := (fun (q25 : Obj.El (fixed ℕ)) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26.stage q25 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ n _ (fun i => q2 (q14.run (q22.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q22) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
          (fun i => 1) q29 (@Transfer.tr_std q26.stage ℕ 1) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i =>
          q2 (q14.run (q22.run (q26.run i))) + 1) (@Transfer.Prog.models_empty q26.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q56 := (fun (q34 : Obj.El q10) (q35 : Reidx q26.stage)
          (q36 : (i : ShelfModel.Sample) → Fin (q2 (q14.run (q22.run (q26.run (q35.run i)))) + 1)) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q22) q26) q35))
          (@Transfer.tr_std _ ℕ _)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q14.run (q22.run (q26.run (q35.run i)))) + 1) (@Transfer.Prog.models_empty q35.stage) q38 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q10 _ q34 _ q36 q39 q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 q34) _ q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMinHy._proof_1 ℕ instMinNat q25 n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q25 _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ q25 q27 q28 q35))
          (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q22) q26) q35)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage Type ℕ) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q43
          (@Transfer.tr_std q35.stage Type ℝ) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q21 _ q20 _ (fun i => q23 (q26.run (q35.run i))) q44 (Rep.reidx (Rep.reidx q24 q26) q35) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q25 _ (fun i => q27 (q35.run i)) q45 (Rep.reidx q28 q35) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ)
          (fixed ℝ) q20 q25) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (q2 (q14.run (q22.run (q26.run (q35.run i)))) + 1)) (@Transfer.Prog.models_empty q35.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q48 (@Transfer.tr_std q35.stage Type ℝ) :); have q50 := (Rep.reidx
          (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q15 q16 q22) q26) q35 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q10 (fixed ℝ)) _ g _ (fun i => q15 (q22.run (q26.run (q35.run i)))) q49 q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ q34 _ q36 q51 q37 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 (fixed ℝ) g q34) _ q52 :); have q54 := (Transfer.tr_eq _ _ (ieval q20 q25)
          (ieval g q34) _ _ q47 q53 :); (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ (hval q34) _ _ _ q41 q42) q54 :) :); (@Transfer.tr_ex q26.stage q10 (fun i => Fin (q2 (q14.run (q22.run (q26.run i))) + 1)) (fun j =>
          hval j = min q25 n ∧ ieval q20 q25 = ieval g j) (fun i j => j.val = min (q27 i) (q2 (q14.run (q22.run (q26.run i)))) ∧ q23 (q26.run i) (q27 i) = q15 (q22.run (q26.run i)) j) q33 q56 :) :);
          have q59 := (@Transfer.tr_std q22.stage Type ℕ :); (@Transfer.tr_all ((q22.stage : ShelfModel.Stage) :) (((fixed ℕ) : Obj) :) (((fun i => ℕ) : (ShelfModel.Sample → Type)) :) (((fun i =>
          ∃ j, hval j = min i n ∧ ieval q20 i = ieval g j) : (Obj.El (fixed ℕ) → Prop)) :) (((fun i i_1 => ∃ j, j.val = min i_1 (q2 (q14.run (q22.run i))) ∧ q23 i i_1 = q15 (q22.run i) j) : (ShelfModel.Sample → ℕ → Prop)) :) q59 q58 :) :);
          have q62 := (@Transfer.tr_ex ((q14.stage : ShelfModel.Stage) :) ((q21 : Obj) :) (((fun i => ℕ → ℝ) : (ShelfModel.Sample → Type)) :) (((fun v => ∀ (i : Obj.El
          (fixed ℕ)), ∃ j, hval j = min i n ∧ ieval v i = ieval g j) : (Obj.El q21 → Prop)) :) (((fun i v => ∀ (i_1 : ℕ), ∃ j, j.val = min i_1 (q2 (q14.run i)) ∧ v i_1 = q15 i j) : (ShelfModel.Sample → (ℕ → ℝ) → Prop)) :) q19 q61 :);
          have q64 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q14.run q63)) (q15 q63) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q62 q64) :) :); (Transfer.discharge _ _ (Arr q10 (fixed ℝ)) _ _ q13 q66 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q68 :)
        exact Transfer.doneClose _ _ q70); clear n liftNat hn this g hg e; intro n g)
    exact ⟨fun i => g ⟨min i n,by omega⟩, fun i => ⟨_,rfl,rfl⟩⟩
  refine ⟨v, fun i => ?_,fun i => ?_⟩ <;> obtain ⟨j,ej,t⟩ := hv i
  · rw [t]; exact hg _
  rw [t,← ej]; exact congrFun e.symm j

theorem Legal.approxNat (hf : Legal f) (hn : (n:ℝˢ) ≼ₐ[horizonH] 1) :
    ∃ g : ℕˢ ⟶ᵢ ℝˢ, ∀ i ≤ n, g i =ₐ[G.v] (f i).val := by
  obtain ⟨g,h,e⟩ := hf.liftNat hn
  exact ⟨g,fun i hi => by simpa only [e,min_eq_left hi] using Scale.res_approx (h i)⟩

end OAI.NumberTheory.RankCircuits.NSA
