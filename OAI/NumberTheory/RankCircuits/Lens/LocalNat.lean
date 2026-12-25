-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Range
public import OAI.NumberTheory.RankCircuits.Lens.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g G : Scale} {a c x : ℝˢ}

set_option maxHeartbeats 4000000 in
/-- A short discrete mean value inequality. -/
theorem Legal.nat_step {F : ℕˢ → G.R} (lf : Legal F) {n : ℕˢ}
    (p : 0 < n) (m : G.Mod n) :
    ∃ i : ℕˢ, i < n ∧ G.res n * (F (i+1) - F i) ≤ F n - F 0 := by
  obtain ⟨f,mf,w⟩ := lf.liftNat (n:=n) (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                            let q4 := Tropic.Step.one q3
                                            have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => hnatCast n) (Tropic.fork q3 2 (fun h => horizonH) fun h =>
                                              Tropic.Step.cost q3 horizonH) }) 0 q4 7 rfl rfl
                                            have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => hnatCast n) (Tropic.fork q3 2 (fun h => horizonH) fun h =>
                                              Tropic.Step.cost q3 horizonH) }) 1 (hnatCast n) 7 rfl rfl
                                            have q8 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 horizonH (Scale.v G))
                                            have q10 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => hnatCast n) (Tropic.fork q3 2 (fun h => horizonH) fun h =>
                                              Tropic.Step.cost q3 horizonH) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                            have q13 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) horizonH
                                            have q15 := fun (q12 : Tropic.Good q3 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q3 true true horizonH) q13 (And.left horizon_inf) (Tropic.Step.of_zero q3 horizonH true q12)
                                            have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => hnatCast n) (Tropic.fork q3 2 (fun h => horizonH) fun h =>
                                              Tropic.Step.cost q3 horizonH) }) 2 horizonH 7 rfl rfl
                                            have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => hnatCast n) (Tropic.fork q3 2 (fun h => horizonH) fun h =>
                                              Tropic.Step.cost q3 horizonH) }) 3 (Tropic.Step.cost q3 horizonH) 7 rfl rfl
                                            have q18 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 horizonH (Scale.v G))
                                            have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q16 _ _ q17 (Tropic.Step.cost_lb q3 horizonH) q15 q18
                                            have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ _ q8)) _ q19
                                            have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q6)) _ q20
                                            have q24 := fun (q1 : ¬Grow horizonH (hnatCast n) 1) => have q5 := (Tropic.Step.cmp_link q3 (Scale.v G) (hnatCast n) q4 m (Tropic.Step.cmp_z q3 horizonH (hnatCast n) q4 q1) :);
                                              have q9 := (Tropic.Mag.weak _ _ _ _ _ _ q7 _ _ q6 m (Tropic.Step.cmp_z q3 horizonH (hnatCast n) q4 q1) (Tropic.Mag.rightMark _ _ _ _ q8) :);
                                              have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q7 q1 q5 _ q9 q10 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                              (@Scale.below G)) q5 _ q21 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q11 q22) :)
                                            exact Classical.byContradiction q24))
  have h : ∃ i : ℕˢ, i < n ∧ (n : ℝˢ) * (f (i+1) - f i) ≤ f n - f 0 := by
    (suffices q0 : ∀ {n : ℕ}, 0 < n → ∀ (f : ℕ → ℝ), ∃ i < n, Nat.cast n * (f (i + 1) - f i) ≤ f n - f 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := fixed ℝ
        have q41 := @instSubHy._proof_1 ℝ Real.instSub (ieval f n) (ieval f 0)
        have q58 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q56 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q55 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.tr_std q7.stage Type ℕ) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q9 (@Transfer.tr_std q7.stage Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q53 := (fun (q13 : ShelfModel.Sample → ℕ → ℝ) (q14 : Rep q7.stage f q13) =>
          have q48 : (∀ (q15 : Obj.El (fixed ℕ)) (q16 : Reidx q7.stage) (q17 : ShelfModel.Sample → ℕ), Rep q16.stage (α := fun (i : ShelfModel.Sample) => ℕ) q15 q17 → Transfer.Tr q16.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℕ) × ℕ)
            (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd (β := fun (ρ : Unit) => ℕ) < ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun (ρ : (_ : Unit) × ℕ) => ℕ)
            (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty q15) n) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) =>
            ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q10 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q10 Transfer.Prog.empty
            (hnatCast n * (ieval f (q15 + OfNat.ofNat (nat_lit 1)) - ieval f q15))) (ieval f n - ieval f (OfNat.ofNat (nat_lit 0))))) fun (i : ShelfModel.Sample) => LT.lt (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst (β := fun
            (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q17 i)) (q2 (q7.run (q16.run i))))) : ℕ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun
            (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q17 i)) (q2 (q7.run (q16.run i)))) : ℕ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q2 (q7.run (q16.run i))) * (q13 (q16.run i) (q17 i + OfNat.ofNat (nat_lit 1)) - q13 (q16.run i) (q17 i)))) (q13 (q16.run i) (q2 (q7.run
            (q16.run i))) - q13 (q16.run i) (OfNat.ofNat (nat_lit 0))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q2 (q7.run
            (q16.run i))) * (q13 (q16.run i) (q17 i + OfNat.ofNat (nat_lit 1)) - q13 (q16.run i) (q17 i)))) (q13 (q16.run i) (q2 (q7.run (q16.run i))) - q13 (q16.run i) (OfNat.ofNat (nat_lit 0)))) : ℝ)) := (fun (q15 : Obj.El (fixed ℕ))
          (q16 : Reidx q7.stage) (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ q17 (@Transfer.Prog.models_empty q16.stage) q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q3 q7) q16) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :);
          let q22 := (ieval f (q15 + 1) :); let q23 := (q22 - ieval f q15 :); have q24 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast n) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run
          (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q7) q16) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q25 :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q10 _ (hnatCast n) _ (fun i => Nat.cast (q2 (q7.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q26 :); have q28 := (@instSubHy._proof_1 ℝ Real.instSub q22 (ieval f q15) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type ℕ) :); have q30 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q29 (@Transfer.tr_std q16.stage Type ℝ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed ℕ) q10) _ f _ (fun i => q13 (q16.run i)) q30
          (Rep.reidx q14 q16) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q16.stage ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat q15 1) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (q15 + 1) _ (fun i => q17 i + 1) q31 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (fixed ℕ) q10 f (q15 + 1)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q22 _ (fun i => q13 (q16.run i) (q17 i + 1)) (@Transfer.Prog.models_empty q16.stage) q35 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q10 f q15) _ (@Transfer.Prog.models_push _ _ _ _ _ q15 _ q17 q31 q18) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval f q15) _
          (fun i => q13 (q16.run i) (q17 i)) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q23 _ (fun i => q13 (q16.run i) (q17 i + 1) - q13 (q16.run i) (q17 i)) q27 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q38) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hnatCast n * q23) _ (fun i => Nat.cast (q2 (q7.run (q16.run i))) * (q13 (q16.run i) (q17 i + 1) - q13 (q16.run i) (q17 i))) (@Transfer.Prog.models_empty q16.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q39) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q10 f n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q31 (Rep.reidx (Rep.reidx q3 q7) q16)) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval f n) _ (fun i => q13 (q16.run i) (q2 (q7.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 (fixed ℕ) q10 f 0) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q31 (@Transfer.tr_std _ ℕ _)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval f 0) _ (fun i => q13 (q16.run i) 0) q43 q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval f n - ieval f 0) _ (fun i => q13 (q16.run i) (q2 (q7.run (q16.run i))) - q13 (q16.run i) 0) q40 (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q45) :);
          have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); (Transfer.tr_and _ _ _ _ q21 q47 :) :); have q49 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i => ℕ) (fun i => i < n ∧ hnatCast n * (ieval f
          (i + 1) - ieval f i) ≤ ieval f n - ieval f 0) (fun i i_1 => i_1 < q2 (q7.run i) ∧ Nat.cast (q2 (q7.run i)) * (q13 i (i_1 + 1) - q13 i i_1) ≤ q13 i (q2 (q7.run i)) - q13 i 0) (@Transfer.tr_std q7.stage Type ℕ) q48 :);
          have q51 := (fun (q50 : ShelfModel.Sample) => q0 (q8 q50) (q13 q50) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeFixed _ _ (Arr (fixed ℕ) q10) _ _ q12 q53 :) :);
          (Transfer.dischargeProof _ _ _ p _ q6 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
        exact Transfer.doneClose _ _ q58); clear n p m f mf w; intro n p f)
    obtain ⟨i, hi, low⟩ := Finset.exists_min_image (Finset.range n)
      (fun i => f (i+1)-f i) ⟨0,Finset.mem_range.mpr p⟩
    refine ⟨i,Finset.mem_range.mp hi,?_⟩
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub] using Finset.sum_le_sum low
  obtain ⟨i, e, low⟩ := h
  refine ⟨i,e,?_⟩
  have k (j : ℕˢ) (l : j ≤ n) : F j = G.res (f j) := by rw [w,min_eq_left l]
  rw [k (i+1) (by (suffices q0 : ∀ (x14 : ℕ), ∀ {x15 : ℕ}, (x14 < x15) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x15 from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _
                        (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11
                        (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i =>
                        q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :);
                        (Transfer.dischargeProof _ _ _ e _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                      exact Transfer.doneClose _ _ q24); clear n p m w i e low k; intro i n e); omega),k i e.le,k n le_rfl,k 0 (by (suffices q0 : ∀ {x14 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x14 from (by
                                                                                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                                                                                       have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                                                         (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                                                                                                         have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) =>
                                                                                                                                         have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :);
                                                                                                                                         have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                                                                                                                                         have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :);
                                                                                                                                         (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                                                                                                       exact Transfer.doneClose _ _ q11); clear n p m w e low k; intro n); omega)]
  rw [← Scale.res_sub (mf _) (mf _), ← Scale.res_mul m ((mf _).sub (mf _)),
      ← Scale.res_sub (mf _) (mf _)]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval f (i + 1) - ieval f i
   let q3 := hnatCast n * q2
   let q4 := Scale.res G q3
   let q5 := ieval f n - ieval f 0
   let q6 := Scale.res G q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q12 := Scale.R.val q6
   let q13 := q5 - q12
   let q15 := Scale.R.val q4
   let q16 := Tropic.Op.sub q9 q15 q12
   let q17 := q3 - q15
   let q18 : (Tropic.Basis q9) := { base := 17, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q5) fun h => ieval f 0)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q13) fun h => q16)
                                      (Tropic.fork q9 5 (fun h => q12) fun h => q15))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 (hnatCast n * q2) q5) fun h => hnatCast n * q2) (Tropic.fork q9 9
     (fun h => q17) fun h => ieval f (i + 1))) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => hnatCast n) fun h => q2) (Tropic.fork q9 13 (fun h => ieval f i) fun h => ieval f n))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q12 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) (Tropic.Op.subRow q9 q15 q12)
   have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q18 7 _ 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 17 rfl rfl) (@Tropic.Op.subRow q9 _ q5)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q12 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Op.subRow q9 q5 q12)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (@Tropic.spot_intro q9 q18 9 q17 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 17 rfl rfl)
     (@Tropic.Op.subRow q9 _ q15))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q25 := Tropic.spot_intro q9 q18 7 (Tropic.Op.sub q9 (hnatCast n * q2) q5) 17 rfl rfl
   have q26 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (hnatCast n * q2) q5)) (@Tropic.Op.leSub q9 _ q5) low
   have q27 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q25 q26)
   have q32 := fun (q30 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q30)
   have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl)
   have q34 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q33)
   have q35 := Tropic.spot_intro q9 q18 13 (ieval f i) 17 rfl rfl
   let q37 := Tropic.Step.two q9
   have q38 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q2 _ (Tropic.spot_intro q9 q18 12 q2 17 rfl rfl) _ _ q35 _ _ (@Tropic.spot_intro q9 q18 10 _ 17 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
   have q39 := Tropic.spot_intro q9 q18 10 (ieval f (i + 1)) 17 rfl rfl
   have q45 := Tropic.spot_intro q9 q18 11 (hnatCast n) 17 rfl rfl
   have q64 := fun (q29 : ¬Tropic.Cmp q9 (Scale.v G) (hnatCast n * q2) q10) => have q43 := (fun (q41 : Tropic.Good q9 false false q2) => Tropic.Step.cmp_z _ _ _ _ q29 (@Tropic.Step.prod_right q9 _ q2 _ rfl q41) :); have q48 := (fun
     (q46 : Tropic.Good q9 false false (hnatCast n)) => Tropic.Step.cmp_z _ _ _ _ q29 (@Tropic.Step.prod_left q9 _ q2 _ rfl q46) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) m q48
     (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q54 := (fun (q40 : Tropic.Cmp q9 q37 q2 (ieval f (i + 1))) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (mf (i + 1))
     (Tropic.Step.cmp_link _ _ _ _ q40 q43) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 12 q2 17 rfl rfl) _ _ q39 q40 q43 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofMul q9 q18 _ _ q45 q2 _ (Tropic.spot_intro q9 q18 12 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 17 rfl rfl) rfl
     (@Tropic.Step.cmp_z q9 _ _ q10 q29))) _ q50 :); have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q44) _ (Tropic.Mag.plus _ _ _ _ q49 _ q51) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 17 rfl rfl) q29 q32 _ q52 (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q57 := (fun (q36 : ¬Tropic.Cmp q9 q37 q2
     (ieval f i)) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q39 q54) (Tropic.Pack.spot (Nat.pow 17 13))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q35 q36) :); (Tropic.Lin.finish q9 q18 false q2 true (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.spot_intro q9 q18 12 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.spot
     (Nat.pow 17 13)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q55) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) q43 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q43 :);
     have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (mf i) q58 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 12 q2 17 rfl rfl) _ _ q35 (Classical.byContradiction q57) q43 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofMul q9 q18 _ _ q45 q2 _
     (Tropic.spot_intro q9 q18 12 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 17 rfl rfl) rfl (@Tropic.Step.cmp_z q9 _ _ q10 q29))) _ q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q59) _
     (Tropic.Mag.plus _ _ _ _ q49 _ q61) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 17 rfl rfl) q29 q32 _ q62 (@Tropic.checked q9 q18 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q63 :)
   have q65 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q64)
   have q66 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q17) (@Iff.refl _) q65
   have q96 := Tropic.spot_intro q9 q18 2 (ieval f 0) 17 rfl rfl
   have q98 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ q96 _ _ (@Tropic.spot_intro q9 q18 14 _ 17 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
   have q99 := Tropic.spot_intro q9 q18 14 (ieval f n) 17 rfl rfl
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ q96 _ _ q99 (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.rzNeg q9 q18 _ q22)
   have q113 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q112)
   have q234 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) 17 rfl rfl
   have q236 := fun (q1 : ¬q4 ≤ q6) => have q69 := (fun (q67 : Tropic.Good q9 false false q16) => have q68 := (@Iff.mpr _ (Tropic.Good q9 true true q16) (Tropic.Op.leSub q9 q15 q12) (Tropic.Step.of_zero _ _ true q67) :); (q1 (Iff.mpr
     (@RTrop.le G q4 q6) q68) :) :); have q75 := (fun (q72 : q15 = q12) => have q73 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q15 q12) q72) :); have q74 := (@Iff.mpr _ (Tropic.Good q9 true true q16)
     (Tropic.Op.leSub q9 q15 q12) q73 :); (q1 (Iff.mpr (@RTrop.le G q4 q6) q74) :) :); have q76 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q4 q6) (Iff.mpr (@Iff.refl _) q75) :); have q78 := (fun (q71 : ¬Tropic.Cmp q9 (Scale.v G) q10 q16) =>
     @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q15 - q12)) (@Iff.refl _) q76 (@Iff.mpr _ _ (@Iff.refl _) q71) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl)
     (Classical.byContradiction q78) q32 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q82 := (fun (q28 : Tropic.Promo q9 false q16 q17) => have q70 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q69 :);
     have q80 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q17 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q28) q69 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 9 q17 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) q66 q70 _ (Tropic.Mag.plus _ _ _ _ q79 _ q80) (@Tropic.checked q9 q18 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 9 q17 17 rfl rfl) q82 :); have q88 := (fun (q86 : Tropic.Good q9 true true q16) => q1 (@Iff.mpr _ _ (@RTrop.le G q4 q6)
     (@Iff.mpr _ _ (Tropic.Op.leSub q9 q15 q12) q86)) :); have q90 := (fun (q14 : ¬Tropic.Promo q9 true q16 q13) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q14 :);
     have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 9)) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q84 :); (Tropic.Lin.finish q9 q18 true q16 true (Tropic.Pack.spot (Nat.pow 17 4))
     (@Tropic.spot_intro q9 _ 4 q16 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q85) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :);
     have q93 := (fun (q11 : ¬Tropic.Cmp q9 (Scale.v G) q10 q13) => have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 3 q13 17 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 0 q10 17 rfl rfl) q11
     (Tropic.Step.cmp_link _ q37 _ _ q91 q69) _ (@Tropic.Mag.plus q9 q18 _ _ q79 _ (@Tropic.Mag.weak q9 q18 _ q37 q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q91 q69
     (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q95 := (fun (q7 : Tropic.Cmp q9 (Scale.v G) q5 q10) => @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q13) (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) q7) (Classical.byContradiction q93) :); have q105 := (fun (q100 : Tropic.Promo q9 true q5 (ieval f n)) => have q101 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100)
     (Tropic.Step.cmp_z _ _ _ _ q95) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ q99 _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (mf n) q101 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q103 := (Tropic.Mag.weak _ _ _ q37 _ _
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ q99 (Tropic.Step.promo_cmp _ _ _ _ q100) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q117 := (fun
     (q115 : Tropic.Cmp q9 q37 q5 q15) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ (@Tropic.Mag.plus q9 q18 _ _
     (@Tropic.Mag.weak q9 q18 _ _ q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q10 _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (@Scale.R.mod G q4) (@Tropic.Step.cmp_link q9 q37 q5 q15 q115 (Tropic.Step.cmp_z _ _ _ _ q95))
     (Tropic.Mag.rootMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q18 _ q37 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9
     (Scale.v G)))) (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q121 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q91 q69
     (Tropic.Mag.rootMark q9 q37) :); have q128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q117 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q5 _
     (@Tropic.Lin.rzPlus q9 q18 _ (Tropic.Lin.rzNeg _ _ _ q19) _ q22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q128 :); have q135 := (fun (q114 : Tropic.Promo q9 false q13 q15) => have q118 := (Tropic.Step.cmp_link _ q37 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q114) (Tropic.Step.cmp_link _ q37 _ _ q91 q69) :); have q124 := (fun (q120 : Tropic.Cmp q9 q37 q5 q16) => have q122 := (Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.plus q9 q18 q37 _
     (@Tropic.Mag.weak q9 q18 q37 q37 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q120 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.rootMark q9 q37)) _
     (@Tropic.Mag.weak q9 q18 q37 q37 q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q114) (Tropic.Step.cmp_link _ q37 _ _ q91 q69)
     (Tropic.Mag.rootMark q9 q37))) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q117 q118 _ q122 (@Tropic.checked q9 q18 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q123 :) :); have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q124 :); have q131 := (fun (q119 : ¬Tropic.Cmp q9 q37 q5 q13) =>
     have q126 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q119 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q125 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))) q126 :); (Tropic.Lin.finish q9 q18 false q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))
     (Tropic.Lin.plus _ _ _ _ _ q129 _ q127) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q95) :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) (Classical.byContradiction q131) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.rootMark q9 q37) :); have q133 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q114) (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.rootMark q9 q37) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q117 q118 _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :);
     have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.spot (Nat.pow 17 6)) q136 :); have q153 := (fun
     (q139 : Tropic.Cmp q9 q37 q13 q15) => have q140 := (Tropic.Step.cmp_link _ _ _ _ q139 (Tropic.Step.cmp_link _ q37 _ _ q91 q69) :); have q144 := (fun (q142 : Tropic.Cmp q9 q37 q5 q16) => have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q117 q140 _ (@Tropic.Mag.plus q9 q18 q37 _ q121 _ (@Tropic.Mag.plus q9 q18 q37 _ (@Tropic.Mag.weak q9 q18 q37 q37 q5 _
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q142 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.rootMark q9 q37)) _ (@Tropic.Mag.weak q9 q18 q37 q37 q13 _
     (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q139 (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.rootMark q9 q37)))) (@Tropic.checked q9 q18 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q144 :); have q149 := (fun (q141 : ¬Tropic.Cmp q9 q37 q5 q13) =>
     have q146 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q141 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q145 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))) q146 :); (Tropic.Lin.finish q9 q18 false q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))
     (Tropic.Lin.plus _ _ _ _ _ q129 _ q147) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q95) :) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) (Classical.byContradiction q149) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.rootMark q9 q37) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q139 (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.rootMark q9 q37) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q117 q140 _ (Tropic.Mag.plus _ _ _ _ q150 _ q151) (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q152 :) :); have q178 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q90) :); have q198 := (fun (q110 : Tropic.Promo q9 true q16 q15) => have q154 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q110) q69 :); have q156 := (fun
     (q138 : Tropic.Cmp q9 q37 q13 q16) => have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q153 q154 _ (@Tropic.Mag.plus q9 q18 q37 _
     (@Tropic.Mag.weak q9 q18 q37 q37 q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q110) q69 (Tropic.Mag.rootMark q9 q37)) _
     (@Tropic.Mag.weak q9 q18 q37 q37 q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q138 (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.rootMark q9 q37)))
     (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :); have q157 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q156 :); have q175 := (fun (q158 : Tropic.Promo q9 true q13
     (ieval f n)) => have q159 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q158) (Tropic.Step.cmp_link _ q37 _ _ q91 q69) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ q99 _ _
     (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (mf n) q159 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q165 := (fun (q162 : Tropic.Cmp q9 q37 q5 q16) => have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 _ _ q160 _
     (@Tropic.Mag.weak q9 q18 _ q37 q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q110) q69 (Tropic.Mag.twoMark q9 (Scale.v G)))) _
     (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.weak q9 q18 _ q37 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q162 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G))) _
     (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.strong q9 q18 _ q37 q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q153 q154) _ (@Tropic.Mag.weak q9 q18 _ q37 q13 _
     (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _ q99 (Tropic.Step.promo_cmp _ _ _ _ q158) (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ q163 (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :) :);
     have q166 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q165 :); have q170 := (fun (q161 : ¬Tropic.Cmp q9 q37 q5 q13) => have q167 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q161 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q167 :); (Tropic.Lin.finish q9 q18 false q5 true
     (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
     (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q168) 0
     (@Tropic.checked q9 q18 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q95) :) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl)
     (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q172 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _ q99
     (Tropic.Step.promo_cmp _ _ _ _ q158) (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q173 := (Tropic.Mag.plus _ _ _ _ q160 _ (Tropic.Mag.plus _ _ _ _ q171 _ q172) :);
     have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ q173 (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q174 :) :);
     have q180 := (fun (q111 : ¬Tropic.Promo q9 false q13 (ieval f 0)) => have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q99 q175) (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q96 q111) :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q157 _ q176 :); (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot
     (Nat.pow 17 3)) (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.spot (Nat.pow 17 6)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.plus _ _ _ _ _ q137 _ q177) 0
     (@Tropic.checked q9 q18 _ 17 rfl rfl) q178 :) :); have q181 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180) :); have q182 := (Tropic.Step.cmp_link _ q37 _ _ q181 (Tropic.Step.cmp_link _ q37 _ _ q91 q69) :);
     have q183 := (Tropic.Mag.weak _ _ _ _ _ _ q96 _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (mf 0) q182 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q188 := (fun (q185 : Tropic.Cmp q9 q37 q5 q16) =>
     have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 _ _ q183 _ (@Tropic.Mag.weak q9 q18 _ q37 q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q110) q69 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.weak q9 q18 _ q37 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q16 _
     (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q185 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.strong q9 q18 _ q37 q15 _
     (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q153 q154) _ (@Tropic.Mag.weak q9 q18 _ q37 q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _ q96 q181
     (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ q186
     (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q187 :) :); have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q188 :); have q193 := (fun
     (q184 : ¬Tropic.Cmp q9 q37 q5 q13) => have q190 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q184 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q189
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q190 :); (Tropic.Lin.finish q9 q18 false q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q191) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q95) :) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) (Classical.byContradiction q193) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q195 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _ q96 q181 (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q196 := (Tropic.Mag.plus _ _ _ _ q183 _
     (Tropic.Mag.plus _ _ _ _ q194 _ q195) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ q196 (@Tropic.checked q9 q18 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q197 :) :); have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 6 q15 17 rfl rfl) q198 :); have q204 := (fun (q109 : ¬Tropic.Promo q9 false q16 q12) =>
     have q200 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 5 q12 17 rfl rfl) q109 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q199 (Tropic.Pack.spot
     (Nat.pow 17 5)) q200 :); have q202 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q16 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q201 :); (Tropic.Lin.finish q9 q18 true q16 true (Tropic.Pack.spot (Nat.pow 17 4))
     (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.spot (Nat.pow 17 5)))) q202 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) q88 :) :); have q205 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q204) :); have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 5 q12 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (@Scale.R.mod G q6) (Tropic.Step.cmp_link _ q37 _ _ q205 q69)
     (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q220 := (fun (q108 : Tropic.Promo q9 false q13 q12) => have q207 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 5 q12 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q108) (Tropic.Step.cmp_link _ q37 _ _ q91 q69) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q211 := (fun (q209 : Tropic.Cmp q9 q37 q5 q16) =>
     have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.plus q9 q18 _ _ q206 _
     (@Tropic.Mag.weak q9 q18 _ q37 q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q13 _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q91 q69 (Tropic.Mag.twoMark q9 (Scale.v G)))) _ (@Tropic.Mag.plus q9 q18 _ _ q207 _
     (@Tropic.Mag.weak q9 q18 _ q37 q5 _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q209 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G)))))
     (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :) :); have q212 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 4 q16 17 rfl rfl) q211 :); have q216 := (fun
     (q208 : ¬Tropic.Cmp q9 q37 q5 q13) => have q213 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) q208 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q212
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q213 :); (Tropic.Lin.finish q9 q18 false q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q214) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q95) :) :); have q217 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) (Classical.byContradiction q216) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q218 := (Tropic.Mag.plus _ _ _ _ q206 _ (Tropic.Mag.plus _ _ _ _ q207 _ q217) :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ q218 (@Tropic.checked q9 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q219 :) :); have q221 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 5 q12 17 rfl rfl) q220 :);
     have q226 := (fun (q107 : ¬Tropic.Promo q9 true q13 q5) => have q222 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q107 :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 5)) q221
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q222 :); have q224 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q13 _ (@Tropic.Lin.rzNeg q9 q18 _ q22)) _ q223 :); (Tropic.Lin.finish q9 q18 true q13 true
     (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q9 q18 3 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) q224 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) q178 :) :);
     have q227 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q226) :); have q229 := (fun (q97 : ¬Tropic.Promo q9 false q5 (ieval f 0)) => have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q99 q105) (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q96 q97) :); (Tropic.Lin.finish q9 q18 true q5 true (Tropic.Pack.spot (Nat.pow 17 1))
     (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q106) 0 (@Tropic.checked q9 q18 _ 17 rfl rfl) q227 :) :);
     have q230 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q229) :); have q231 := (Tropic.Step.cmp_link _ q37 _ _ q230 (Tropic.Step.cmp_z _ _ _ _ q95) :); have q232 := (Tropic.Mag.weak _ _ _ _ _ _ q96 _ _
     (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) (mf 0) q231 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q233 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) _ _ q96 q230 (Tropic.Step.cmp_z _ _ _ _ q95)
     (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q5 17 rfl rfl) q95 q32 _ (Tropic.Mag.plus _ _ _ _ q232 _ q233) q234 :);
     (Tropic.Mag.finish _ _ q235 :)
   exact Classical.byContradiction q236)

set_option maxHeartbeats 4000000 in
theorem telescope_nat {f : ℕˢ → G.R} (hG : g ≤ G)
    {n : ℕˢ} (m : g.Mod n)
    (step : ∀ i : ℕˢ, i < n → (f i).val + x ≤ₐ[g.v] (f (i+1)).val)
    (lf : Legal f) :
    (f 0).val + n*x ≤ₐ[g.v] (f n).val := by
  rcases eq_or_lt_of_le (show 0 ≤ n by (suffices q0 : ∀ {x10 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x10 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                             have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _
                                             (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                           exact Transfer.doneClose _ _ q11); clear n m step; intro n); exact n.zero_le) with rfl|p
  · rw [hnatCast_zero]; (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         have q4 := Tropic.Op.scaleMul _ (Tropic.Step.zero q3) x (0 * x) _ _ rfl (Tropic.Op.zeroRow q3)
                         let q5 := Scale.R.val (f 0) + 0 * x - Scale.R.val (f 0)
                         let q6 := max q5 0
                         let q7 := Tropic.Op.sub q3 q6 (Tropic.Step.zero q3)
                         let q8 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 0 * x) fun h => x) (Tropic.fork q3 2 (fun h => Scale.R.val (f 0)) fun h => Scale.R.val
                                                           (f 0) + 0 * x)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q5) fun h => Tropic.Op.sub q3 q6 q5) (Tropic.fork q3 6 (fun h => q6) (Tropic.fork q3 7 (fun h => q7) fun h =>
                           Tropic.Step.zero q3))) }
                         have q9 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q8 0 (0 * x) 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 x 17 rfl rfl) _ _ q4
                         have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 2 _ 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 0 (0 * x) 17 rfl rfl) _ _
                           (@Tropic.spot_intro q3 q8 3 _ 17 rfl rfl) rfl)
                         have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 q8 4 q5 17 rfl rfl) q6 _ (@Tropic.spot_intro q3 q8 6 q6 17 rfl rfl)
                           (@Tropic.Op.subRow q3 q6 q5)) _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q7 _ (@Tropic.spot_intro q3 q8 7 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 8 _ 17 rfl rfl) q6 _
                           (@Tropic.spot_intro q3 q8 6 q6 17 rfl rfl) (@Tropic.Op.subRow q3 q6 _)))
                         have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q5 _ (@Tropic.spot_intro q3 q8 4 q5 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 2 _ 17 rfl rfl) _ _
                           (@Tropic.spot_intro q3 q8 3 _ 17 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q11
                         have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
                         have q14 := Tropic.spot_intro q3 q8 8 (Tropic.Step.zero q3) 17 rfl rfl
                         have q15 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                         have q18 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q7 _ (@Tropic.spot_intro q3 q8 7 q7 17 rfl rfl) _ _ q14 q6 _ (Tropic.spot_intro q3 q8 6 q6 17 rfl rfl)
                           (@Tropic.Op.subRow q3 q6 _)))
                         let q22 := Tropic.Step.one q3
                         have q26 := fun (q24 : Tropic.Good q3 false false q22) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
                         have q41 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (f 0) + 0 * x) (Scale.R.val (f 0))) => have q23 := (fun (q21 : ¬Tropic.Cmp q3 (Scale.v g) q22 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
                           have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 :); have q29 := (fun (q17 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q7) => have q19 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q3 q8 7 q7 17 rfl rfl) q17 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 17 7)) q19 :);
                           (Tropic.Lin.finish q3 q8 false q6 false (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q3 q8 6 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))))
                           (Tropic.Lin.plus _ _ _ _ _ q18 _ q20) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q27 :) :); have q32 := (fun (q16 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q6 q5)) => have q30 := (Tropic.Op.maxComp q3 q5
                           (Tropic.Step.zero q3) q16 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 q30 :) :); have q33 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q32) :);
                           have q34 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q14 q15)
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q34 :); have q39 := (fun (q36 : Tropic.Good q3 true true q7) => have q37 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q5 (Tropic.Step.zero q3)) q36 :);
                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 q37 :) :); (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1)
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 2)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 17 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q35) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q39 :)
                         exact Classical.byContradiction q41)
  obtain ⟨i, e, low⟩ := lf.nat_step p (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := Tropic.Step.one q3
                                           let q7 := Tropic.Step.cost q3 (Scale.v g)
                                           have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q9 := Tropic.Op.sub q3 2 (Scale.v g)
                                           let q10 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v g)) (Tropic.fork q3 3 (fun h => hnatCast n)
                                             (Tropic.fork q3 4 (fun h => 2) fun h => q9)) }
                                           have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl)
                                           have q12 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q11)
                                           have q13 := Tropic.spot_intro q3 q10 2 (Scale.v g) 11 rfl rfl
                                           have q15 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q10 _ (@Tropic.Lin.rscale q3 q10 _ _ (@Tropic.spot_intro q3 q10 4 _ 11 rfl rfl) q4 _
                                             (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q10 q9 _ (@Tropic.spot_intro q3 q10 5 q9 11 rfl rfl) _ _ q13 _ _
                                             (@Tropic.spot_intro q3 q10 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                           have q17 := @Iff.mp _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 2 (Scale.v g)) (Scale.two_le g)
                                           have q18 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q10 5 q9 11 rfl rfl) q17
                                           have q21 := fun (q14 : ¬Tropic.Promo q3 true q4 (Scale.v g)) => have q16 := (Tropic.Lin.ofNotPromo q3 q10 q4 true (Scale.v g) (Tropic.Pack.spot (Nat.pow 11 2)) q13 q14 :);
                                             have q19 := (Tropic.Lin.plus q3 q10 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q18 :);
                                             (Tropic.Lin.finish q3 q10 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 1 (@Tropic.checked q3 q10 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                           have q22 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21)
                                           let q23 := Tropic.Step.two q3
                                           have q26 := Tropic.spot_intro q3 q10 3 (hnatCast n) 11 rfl rfl
                                           have q29 := fun (q27 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
                                           have q39 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                           have q41 := fun (q1 : ¬Scale.Mod G (hnatCast n)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast n) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.v g) (hnatCast n) q4 m q5 :);
                                             have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) hG (Tropic.Step.cmp_link _ q23 _ _ q22 q6) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q34 := (fun
                                             (q25 : Tropic.Cmp q3 q23 q7 q4) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) q25 q29
                                             (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q7 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q12 _ q30)
                                             (@Tropic.checked q3 q10 _ 11 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) m q5 q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) _ _ q26 q1 q6 _ q32 (@Tropic.checked q3 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Mag.weak _ _ _ q23 _ _
                                             (Tropic.spot_intro q3 q10 0 q7 11 rfl rfl) _ _ q13 (Tropic.Step.cost_ub _ _ q34) q29 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q12 _
                                             (Tropic.Mag.plus _ _ _ _ q24 _ q35) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ q36 (@Tropic.checked q3 q10 _ 11 rfl rfl) :);
                                             have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) m q5 q37 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) _ _ q26 q1 q6 _ q38 q39 :); (Tropic.Mag.finish _ _ q40 :)
                                           exact Classical.byContradiction q41))
  have s : x ≤ₐ[g.v] (f (i+1) - f i).val := by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                let q4 := Tropic.Step.one q3
                                                let q5 := Scale.R.val (f (i + 1))
                                                let q6 := max (Scale.R.val (f i) + x - q5) 0
                                                have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q4 q6) (@Iff.refl _) (step _ e)
                                                let q9 := x - Scale.R.val (f (i + 1) - f i)
                                                let q10 := max q9 0
                                                let q11 := Tropic.Step.zero q3
                                                let q12 := Tropic.Op.sub q3 q10 q11
                                                let q13 : (Tropic.Basis q3) := { base := 27, env := Tropic.fork q3 6 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => q10)) (Tropic.fork q3 4
                                                                                   (Tropic.fork q3 3 (fun h => q12) fun h => q5 - Scale.R.val (f i)) (Tropic.fork q3 5 (fun h => Scale.R.val (f i)) fun h => q5))) (Tropic.fork q3 9
                                                  (Tropic.fork q3 7 (fun h => q9) (Tropic.fork q3 8 (fun h => x) fun h => Tropic.Op.sub q3 q10 q9)) (Tropic.fork q3 11 (Tropic.fork q3 10 (fun h => q11) fun h => Scale.R.val (f i) + x)
                                                  (Tropic.fork q3 12 (fun h => Scale.R.val (f i) + x - q5) fun h => Tropic.Op.sub q3 q6 (Scale.R.val (f i) + x - q5)))) }
                                                have q14 := Tropic.spot_intro q3 q13 4 (q5 - Scale.R.val (f i)) 27 rfl rfl
                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q13 7 q9 27 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q3 q13 8 x 27 rfl rfl) (Tropic.Op.subRow q3 x (q5 - Scale.R.val (f i)))
                                                have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q13 9 _ 27 rfl rfl) _ _ (Tropic.spot_intro q3 q13 7 q9 27 rfl rfl) _ _ (Tropic.spot_intro q3 q13 2 q10 27 rfl rfl)
                                                  (Tropic.Op.subRow q3 q10 q9)
                                                have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 27 rfl rfl) q5 _
                                                  (@Tropic.spot_intro q3 _ 6 q5 27 rfl rfl) (@Tropic.Op.subRow q3 q5 _)) _ q17
                                                have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 q12 _ (@Tropic.spot_intro q3 q13 3 q12 27 rfl rfl) q11 _
                                                  (@Tropic.spot_intro q3 q13 10 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q3 q13 2 q10 27 rfl rfl) (@Tropic.Op.subRow q3 q10 q11))) _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _
                                                  (@Tropic.spot_intro q3 q13 5 _ 27 rfl rfl) x _ (Tropic.spot_intro q3 q13 8 x 27 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 11 _ 27 rfl rfl) rfl))
                                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 12 _ 27 rfl rfl) q5 _ (@Tropic.spot_intro q3 q13 6 q5 27 rfl rfl) _ _
                                                  (@Tropic.spot_intro q3 q13 11 _ 27 rfl rfl) (@Tropic.Op.subRow q3 _ q5)) _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 13 _ 27 rfl rfl) _ _
                                                  (@Tropic.spot_intro q3 q13 12 _ 27 rfl rfl) q6 _ (@Tropic.spot_intro q3 q13 0 q6 27 rfl rfl) (@Tropic.Op.subRow q3 q6 _)))
                                                have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q11)
                                                have q23 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q3 q13 10 q11 27 rfl rfl) q22
                                                have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q21) (Tropic.Pack.spot (Nat.pow 27 10)) q23
                                                let q27 := Tropic.Step.two q3
                                                have q28 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 q12 _ (@Tropic.spot_intro q3 q13 3 q12 27 rfl rfl) q11 _
                                                  (Tropic.spot_intro q3 q13 10 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q3 q13 2 q10 27 rfl rfl) (@Tropic.Op.subRow q3 q10 q11)))
                                                have q29 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q3 q13 10 q11 27 rfl rfl) rfl
                                                have q42 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q3 q13 13 _ 27 rfl rfl) (@Tropic.Op.maxX q3 _ q11)
                                                have q55 := Tropic.checked q3 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                                                have q57 := fun (q1 : ¬AlmostLE (Scale.v g) x (Scale.R.val (f (i + 1) - f i))) => have q33 := (fun (q32 : ¬Tropic.Cmp q3 (Scale.v g) q4 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :);
                                                  have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q36 := (fun (q26 : ¬Tropic.Cmp q3 q27 q10 q12) =>
                                                  have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q13 3 q12 27 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q29
                                                  (Tropic.Pack.spot (Nat.pow 27 3)) q30 :); (Tropic.Lin.finish q3 q13 false q10 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q3 q13 2 q10 27 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q3 q13 _ 27 rfl rfl) q34 :) :);
                                                  have q38 := (fun (q25 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 (Tropic.Op.maxComp q3 q9 q11 q25) :);
                                                  have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q3 q13 9 _ 27 rfl rfl) q39 :);
                                                  have q48 := (fun (q45 : Tropic.Good q3 true true q12) => have q46 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q3 q9 q11) q45 :); (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q36) q34 q46 :) :); have q50 := (fun (q8 : ¬Tropic.Promo q3 true q12 q6) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                  (Tropic.spot_intro q3 q13 0 q6 27 rfl rfl) q8 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q41 (Tropic.Pack.spot (Nat.pow 27 13)) q42 :);
                                                  have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q40 _ q43 :); (Tropic.Lin.finish q3 q13 true q12 true (Tropic.Pack.spot (Nat.pow 27 3))
                                                  (@Tropic.spot_intro q3 _ 3 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4))
                                                  (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                  (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 13)))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q24 _ q44) 0 (@Tropic.checked q3 q13 _ 27 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :);
                                                  have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 1 q4 27 rfl rfl) _ _
                                                  (Tropic.spot_intro q3 q13 2 q10 27 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
                                                  (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q27 q10 _ (Tropic.spot_intro q3 q13 2 q10 27 rfl rfl) q12 _ (Tropic.spot_intro q3 q13 3 q12 27 rfl rfl)
                                                  (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q13 _ q27 q12 _ (Tropic.spot_intro q3 q13 3 q12 27 rfl rfl) q6 _
                                                  (Tropic.spot_intro q3 q13 0 q6 27 rfl rfl) q51 q52 (@Tropic.Mag.twoMark q3 _))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q13 0 q6 27 rfl rfl) _ _
                                                  (Tropic.spot_intro q3 q13 1 q4 27 rfl rfl) q7 (Tropic.Step.cmp_link _ q27 _ _ q51 q52) _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                exact Classical.byContradiction q57)
  have nn : (0 : ℝˢ) ≤ n := by (suffices q0 : ∀ {x15 : ℕ}, @LE.le ℝ _ 0 (Nat.cast x15) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                     have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast
                                     (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :);
                                     (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                   exact Transfer.doneClose _ _ q13); clear n m step p e low; intro n); positivity
  have s' : n*x ≤ₐ[g.v] (n : ℝˢ) * (f (i+1) - f i).val := by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 : (Hy ℝ) := hnatCast n
                                                              let q3 := q2 * x
                                                              let q4 := Scale.R.val (f (i + 1) - f i)
                                                              let q5 := q2 * q4
                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                              let q9 := x - q4
                                                              let q10 := max q9 0
                                                              let q11 := q3 - q5
                                                              let q12 := max q11 0
                                                              let q13 := Tropic.Step.zero q8
                                                              let q14 := Tropic.Op.sub q8 q12 q13
                                                              let q15 := Tropic.Step.one q8
                                                              let q16 := q2 * (x - q4)
                                                              let q17 := Tropic.Op.mul q8 x q2
                                                              let q18 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q14) fun h => q13) (Tropic.fork q8 2
                                                                                                 (fun h => q12) fun h => Tropic.Op.sub q8 q10 q9)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q9) fun h => q10) (Tropic.fork q8 6 (fun h =>
                                                                                                 q15) fun h => q2))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q16) fun h => q11) (Tropic.fork q8 10 (fun h => q5)
                                                                fun h => q3)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 q12 q11) fun h => q17) (Tropic.fork q8 14 (fun h => Tropic.Op.mul q8 q4 q2) fun h =>
                                                                Tropic.Op.mul q8 q9 q2))) }
                                                              have q19 := Tropic.spot_intro q8 q18 3 (Tropic.Op.sub q8 q10 q9) 23 rfl rfl
                                                              have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q18 4 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 5 q10 23 rfl rfl) (Tropic.Op.subRow q8 q10 q9)
                                                              have q21 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                              have q23 := Tropic.Lin.ofGood _ _ true q9 false _ _ q19 (Tropic.Op.maxX q8 q9 q13)
                                                              have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 12 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q8 q18 9 q11 23 rfl rfl) q12 _
                                                                (@Tropic.spot_intro q8 q18 2 q12 23 rfl rfl) (@Tropic.Op.subRow q8 q12 q11)) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q14 _
                                                                (Tropic.spot_intro q8 q18 0 q14 23 rfl rfl) q13 _ (@Tropic.spot_intro q8 q18 1 q13 23 rfl rfl) q12 _ (@Tropic.spot_intro q8 q18 2 q12 23 rfl rfl)
                                                                (@Tropic.Op.subRow q8 q12 q13)))
                                                              have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q11 _ (@Tropic.spot_intro q8 q18 9 q11 23 rfl rfl) q5 _
                                                                (@Tropic.spot_intro q8 q18 10 q5 23 rfl rfl) q3 _ (@Tropic.spot_intro q8 q18 11 q3 23 rfl rfl) (@Tropic.Op.subRow q8 q3 q5))) _ q27
                                                              have q29 := Tropic.Expand.root q8 q2 x q3 q17 rfl (Tropic.Expand.insComm q8 q2 x)
                                                              have q30 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q8 q18 11 q3 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 13 q17 23 rfl rfl) q29
                                                              have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (@Tropic.Lin.req q8 q18 q5 _ (@Tropic.spot_intro q8 q18 10 q5 23 rfl rfl) _ _
                                                                (@Tropic.spot_intro q8 q18 14 _ 23 rfl rfl) (@Tropic.Expand.root q8 q2 q4 q5 _ rfl (@Tropic.Expand.insComm q8 q2 q4)))
                                                              have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q8 q18 q16 _ (@Tropic.spot_intro q8 q18 8 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 15 _ 23 rfl rfl)
                                                                (@Tropic.Expand.root q8 q2 q9 q16 _ rfl (@Tropic.Expand.insComm q8 q2 q9))) _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 15 _ 23 rfl rfl) _ _
                                                                (@Tropic.spot_intro q8 q18 14 _ 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q18 13 q17 23 rfl rfl) (@Tropic.Expand.sub q8 x q4 q9 q2 q17 _ (@Tropic.Op.subRow q8 x q4) rfl rfl))
                                                              have q33 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
                                                              have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
                                                              have q35 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q18 1 q13 23 rfl rfl) q34
                                                              have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q33) (Tropic.Pack.spot (Nat.pow 23 1)) q35
                                                              let q39 := Tropic.Step.two q8
                                                              have q40 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q14 _ (Tropic.spot_intro q8 q18 0 q14 23 rfl rfl) q13 _
                                                                (Tropic.spot_intro q8 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 2 q12 23 rfl rfl) (@Tropic.Op.subRow q8 q12 q13)))
                                                              have q41 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q8 q18 1 q13 23 rfl rfl) rfl
                                                              have q46 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v g) q15 q10) (@Iff.refl _) s
                                                              have q73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 6 q15 23 rfl rfl)
                                                              have q74 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q73)
                                                              have q84 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                                                              have q86 := fun (q1 : ¬AlmostLE (Scale.v g) q3 q5) => have q45 := (fun (q44 : ¬Tropic.Cmp q8 (Scale.v g) q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :);
                                                                have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q46) :); have q49 := (fun (q38 : ¬Tropic.Cmp q8 q39 q12 q14) =>
                                                                have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q18 0 q14 23 rfl rfl) q38 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                (Nat.pow 23 1)) q41 (Tropic.Pack.spot (Nat.pow 23 0)) q42 :); (Tropic.Lin.finish q8 q18 false q12 false (Tropic.Pack.spot (Nat.pow 23 2))
                                                                (Tropic.spot_intro q8 q18 2 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                                (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0))))
                                                                (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0 (@Tropic.checked q8 q18 _ 23 rfl rfl) q47 :) :); have q51 := (fun (q37 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q12 q11)) =>
                                                                Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 (Tropic.Op.maxComp q8 q11 q13 q37) :); have q52 := (Tropic.Step.of_zero _ _ true
                                                                (Classical.byContradiction q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q18 12 _ 23 rfl rfl) q52 :); have q59 := (fun
                                                                (q56 : Tropic.Good q8 true true q14) => have q57 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q8 q11 q13) q56 :); (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q49) q47 q57 :) :); have q61 := (fun (q26 : ¬Tropic.Promo q8 true q14 q16) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                (Tropic.spot_intro q8 q18 8 q16 23 rfl rfl) q26 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q53 (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 23 8))) q54 :); (Tropic.Lin.finish q8 q18 true q14 true (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q8 q18 0 q14 23 rfl rfl)
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                                                (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 23 13))))))) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q55) 0 (@Tropic.checked q8 q18 _ 23 rfl rfl) q59 :) :); have q64 := (fun
                                                                (q25 : Tropic.Good q8 true true q9) => have q62 := (Tropic.Step.prod_sign q8 q2 q9 q16 rfl false true (trop_hnatCast n) q25 :); (Tropic.Step.promo_sign q8 q14 q16 true
                                                                (Classical.byContradiction q61) q62 :) :); have q66 := (fun (q6 : ¬Tropic.Promo q8 true q9 q10) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                (Tropic.spot_intro q8 q18 5 q10 23 rfl rfl) q6 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q22 (Tropic.Pack.spot
                                                                (Nat.pow 23 3)) q23 :); (Tropic.Lin.finish q8 q18 true q9 true (Tropic.Pack.spot (Nat.pow 23 4)) (@Tropic.spot_intro q8 _ 4 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0
                                                                (@Tropic.checked q8 q18 _ 23 rfl rfl) q64 :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _
                                                                (Classical.byContradiction q61) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 :); have q72 := (fun (q68 : Tropic.Good q8 false false q9) =>
                                                                Tropic.Step.cmp_link _ q39 _ _ q69 q70 (Tropic.Step.prod_right q8 q2 q9 q16 rfl q68) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                (Tropic.spot_intro q8 q18 6 q15 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q12 23 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                                (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q78 := (fun (q76 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ q39 _ _ q69 q70
                                                                (Tropic.Step.prod_left q8 q2 q9 q16 rfl q76) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 7 q2 23 rfl rfl) _ _
                                                                (Tropic.spot_intro q8 q18 6 q15 23 rfl rfl) m q78 (Tropic.Mag.rootMark q8 (Scale.v g)) :); have q80 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q75 _ q79) :);
                                                                have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q14 23 rfl rfl) (Classical.byContradiction q49) q47
                                                                (Tropic.Mag.twoMark q8 (Scale.v g)) :); have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (@Tropic.Mag.ofMul q8 q18 q2 _
                                                                (Tropic.spot_intro q8 q18 7 q2 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q18 4 q9 23 rfl rfl) q16 _ (Tropic.spot_intro q8 q18 8 q16 23 rfl rfl) rfl
                                                                (@Tropic.Step.cmp_link q8 q39 q14 q16 q69 q70))) _ q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q39 q14 _
                                                                (Tropic.spot_intro q8 q18 0 q14 23 rfl rfl) q16 _ (Tropic.spot_intro q8 q18 8 q16 23 rfl rfl) q69 q70 (Tropic.Mag.twoMark q8 (Scale.v g))) _ (@Tropic.Mag.weak q8 q18 _ q39 q9 _
                                                                (Tropic.spot_intro q8 q18 4 q9 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 5 q10 23 rfl rfl) q67 q72 (Tropic.Mag.twoMark q8 (Scale.v g)))) :);
                                                                have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 5 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q15 23 rfl rfl) q46
                                                                (Tropic.Step.cmp_link _ q39 _ _ q67 q72) _ (Tropic.Mag.plus _ _ _ _ q80 _ q83) q84 :); (Tropic.Mag.finish _ _ q85 :)
                                                              exact Classical.byContradiction q86)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast n
   let q3 := Scale.R.val (f 0) + q2 * x
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q9 := q2 - Scale.R.val (Scale.res G q2)
   let q12 := q3 - Scale.R.val (f n)
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q6
   let q15 := Tropic.Op.sub q6 q13 q14
   let q16 := f (i + 1) - f i
   let q17 := Scale.R.val q16
   let q18 := Tropic.Step.cost q6 (Scale.v g)
   let q19 := Tropic.Op.sub q6 (Scale.R.val (Scale.res G q2) * q17) (Scale.R.val (f n) - Scale.R.val (f 0))
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := Tropic.Op.sub q6 2 (Scale.v g)
   let q22 : (Tropic.Basis q6) := { base := 41, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q18) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v g)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                      q2) fun h => q9) (Tropic.fork q6 5 (fun h => q13) fun h => Scale.R.val (f (i + 1)) - Scale.R.val (f i)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q9 * q17) (Tropic.fork q6 8 (fun h => q15)
                                      fun h => Scale.R.val (f 0))) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q2 * x) fun h => q3) (Tropic.fork q6 12 (fun h => q12) fun h => Scale.R.val (f n))))) (Tropic.fork q6 20 (Tropic.fork q6 16
     (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 q13 q12) (Tropic.fork q6 15 (fun h => q14) fun h => Scale.R.val (f n) - Scale.R.val (f 0))) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => q19) fun h => Scale.R.val (Scale.res G q2) * q17)
     (Tropic.fork q6 19 (fun h => q2 * x - q2 * q17) fun h => q2 * q17))) (Tropic.fork q6 23 (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 (max (q2 * x - q2 * q17) 0) (q2 * x - q2 * q17)) (Tropic.fork q6 22 (fun h => max
     (q2 * x - q2 * q17) 0) fun h => Tropic.Op.mul q6 (Scale.R.val (f (i + 1)) - Scale.R.val (f i)) (Scale.R.val (Scale.res G q2)))) (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => Tropic.Op.mul q6 (Scale.R.val (f (i + 1)) - Scale.R.val
     (f i)) q2) fun h => Tropic.Op.mul q6 q9 (Scale.R.val (f (i + 1)) - Scale.R.val (f i))) (Tropic.fork q6 26 (fun h => 2) fun h => q21)))) }
   have q23 := Tropic.spot_intro q6 q22 13 (Scale.R.val (f n)) 41 rfl rfl
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 12 q12 41 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q6 q22 11 q3 41 rfl rfl) (Tropic.Op.subRow q6 q3 (Scale.R.val (f n)))
   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q22 14 _ 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 12 q12 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (Tropic.Op.subRow q6 q13 q12)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 9 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 10 _ 41 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 11 q3 41 rfl rfl) rfl) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 16 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 9 _ 41 rfl rfl) _ _ q23 (@Tropic.Op.subRow q6 _ _))) _
     (@Tropic.Lin.radd q6 q22 q19 _ (@Tropic.spot_intro q6 q22 17 q19 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 16 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 18 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q15 _ (@Tropic.spot_intro q6 q22 8 q15 41 rfl rfl) q14 _ (@Tropic.spot_intro q6 q22 15 q14 41 rfl rfl) q13 _
     (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (@Tropic.Op.subRow q6 q13 q14))) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 21 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 22 _ 41 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.req q6 q22 _ _ (@Tropic.spot_intro q6 q22 18 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 23 _ 41 rfl rfl) (@Tropic.Expand.root q6 _ _ _ _ rfl (@Tropic.Expand.insComm q6 _ _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 20 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 10 _ 41 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ q30
   have q32 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req q6 q22 _ _ (@Tropic.spot_intro q6 q22 20 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 24 _ 41 rfl rfl) (@Tropic.Expand.root q6 q2 _ _ _ rfl (@Tropic.Expand.insComm q6 q2 _)))
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q6 q22 _ _ (@Tropic.spot_intro q6 q22 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 25 _ 41 rfl rfl) (@Tropic.Expand.root q6 q9 _ _ _ rfl rfl)) _ (@Tropic.Lin.radd q6 q22 _ _
     (@Tropic.spot_intro q6 q22 25 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 23 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 24 _ 41 rfl rfl) (@Tropic.Expand.sub q6 q2 _ q9 _ _ _ (@Tropic.Op.subRow q6 q2 _)
     (@Tropic.Expand.insComm q6 q2 _) (@Tropic.Expand.insComm q6 _ _)))
   have q34 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ q34
   have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q37 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q22 15 q14 41 rfl rfl) q36
   let q40 := Tropic.Step.two q6
   have q41 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q15 _ (@Tropic.spot_intro q6 q22 8 q15 41 rfl rfl) q14 _ (Tropic.spot_intro q6 q22 15 q14 41 rfl rfl) q13 _
     (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (@Tropic.Op.subRow q6 q13 q14)))
   have q42 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q6 q22 15 q14 41 rfl rfl) rfl
   have q56 := @Iff.mp (Scale.R.val (Scale.res G q2 * q16) ≤ Scale.R.val (f n - f 0)) (Tropic.Good q6 true true q19) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) low)
   have q57 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q22 17 q19 41 rfl rfl) q56
   have q65 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q6 q22 21 _ 41 rfl rfl) (@Tropic.Op.maxX q6 _ q14)
   have q79 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl)
   have q80 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q79)
   have q81 := Tropic.spot_intro q6 q22 2 (Scale.v g) 41 rfl rfl
   have q85 := fun (q83 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q83)
   have q100 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 26 _ 41 rfl rfl) q7 _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q22 q21 _ (@Tropic.spot_intro q6 q22 27 q21 41 rfl rfl) _ _ q81 _ _ (@Tropic.spot_intro q6 q22 26 _ 41 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q101 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 2 (Scale.v g)) (Scale.two_le g)
   have q102 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q22 27 q21 41 rfl rfl) q101
   have q105 := fun (q99 : ¬Tropic.Promo q6 true q7 (Scale.v g)) => have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q81 q99) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 27))) q102 :); (Tropic.Lin.finish q6 q22 true q7 true (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 41 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 27)) (Tropic.Pack.spot (Nat.pow 41 2)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 27)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q100 _ q103) 1 (@Tropic.checked q6 q22 _ 41 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105)
   have q107 := Tropic.Step.cmp_link _ q40 _ _ q106 (@Tropic.Step.cmp_z q6 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) s'))
   have q108 := Tropic.Mag.weak _ _ _ _ _ _ q81 _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) hG q107 (Tropic.Mag.rootMark q6 (Scale.v G))
   have q127 := fun (q1 : ¬AlmostLE (Scale.v g) q3 (Scale.R.val (f n))) => have q46 := (fun (q45 : ¬Tropic.Cmp q6 (Scale.v g) q7 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q46) (@Tropic.Step.cmp_z q6 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) s')) :); have q49 := (fun (q39 : ¬Tropic.Cmp q6 q40 q13 q15) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q22 8 q15 41 rfl rfl) q39 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 15)) q42 (Tropic.Pack.spot (Nat.pow 41 8)) q43 :); (Tropic.Lin.finish q6 q22 false q13 false (Tropic.Pack.spot
     (Nat.pow 41 5)) (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q6 q22 _ 41 rfl rfl) q47 :) :); have q51 := (fun
     (q38 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q13 q12)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 (Tropic.Op.maxComp q6 q12 q14 q38) :); have q52 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q22 14 _ 41 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 15)) q37 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 14))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q35) _ q54 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (Classical.byContradiction q46) (@Tropic.Step.cmp_z q6 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) s')) (Tropic.Mag.rootMark q6 (Scale.v g)) :); have q62 := (fun (q58 : Tropic.Promo q6 true q15 (max
     (q2 * x - q2 * q17) 0)) => have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q40 q13 _ (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) q15 _ (Tropic.spot_intro q6 q22 8 q15 41 rfl rfl)
     (Classical.byContradiction q49) q47 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q22 _ q40 q15 _ (Tropic.spot_intro q6 q22 8 q15 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 22 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q6 q15 _ _ q58)
     (@Tropic.Step.cmp_link q6 q40 q13 q15 (Classical.byContradiction q49) q47) (@Tropic.Mag.twoMark q6 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q22 22 _ 41 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s') (@Tropic.Step.cmp_link q6 q40 q15 _ (@Tropic.Step.promo_cmp q6 q15 _ _ q58) (@Tropic.Step.cmp_link q6 q40 q13 q15 (Classical.byContradiction q49) q47)) _ q60
     (@Tropic.checked q6 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q22 22 _ 41 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 17))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) q63 :); have q72 := (fun (q69 : Tropic.Good q6 true true q15) => have q70 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q6 q12 q14) q69 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 q70 :) :); have q74 := (fun (q11 : ¬Tropic.Promo q6 true q15 (q9 * q17)) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q6 q22 7 _ 41 rfl rfl) q11 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 21)) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ q55 _
     (Tropic.Lin.plus _ _ _ _ _ q64 _ q67) :); (Tropic.Lin.finish q6 q22 true q15 true (Tropic.Pack.spot (Nat.pow 41 8)) (@Tropic.spot_intro q6 _ 8 q15 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot
     (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 25)) (Tropic.Pack.spot (Nat.pow 41 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24)))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))))) q68 0 (@Tropic.checked q6 q22 _ 41 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q74) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 :); have q78 := (fun (q10 : Tropic.Good q6 false false q9) => Tropic.Step.cmp_link _ q40 _ _ q75 q76
     (@Tropic.Step.prod_left q6 q9 _ _ rfl q10) :); have q92 := (fun (q90 : Tropic.Good q6 false false (Scale.R.val (f (i + 1)) - Scale.R.val (f i))) => Tropic.Step.cmp_link _ q40 _ _ q75 q76 (@Tropic.Step.prod_right q6 q9 _ _ rfl q90) :);
     have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q22 6 _ 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) (@Scale.R.mod G q16) q92 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
     have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q40 q13 _ (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) q15 _ (Tropic.spot_intro q6 q22 8 q15 41 rfl rfl)
     (Classical.byContradiction q49) q47 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q22 _ q40 q15 _ (Tropic.spot_intro q6 q22 8 q15 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 7 _ 41 rfl rfl) q75 q76 (Tropic.Mag.twoMark q6
     (Scale.v G)))) :); have q115 := (fun (q8 : ¬Tropic.Cmp q6 (Scale.v G) q7 q9) => have q97 := (fun (q82 : Tropic.Cmp q6 q40 q18 q7) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) q82 q85 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q80 _ q86)
     (@Tropic.checked q6 q22 _ 41 rfl rfl) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (Classical.byContradiction q46) (@Tropic.Step.cmp_z q6 _ q7 _
     (@Iff.mp _ _ (@Iff.refl _) s')) q87 :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.ofUnit q6 q22 _ _ (@Tropic.Mag.ofMul q6 q22 q9 _ (Tropic.spot_intro q6 q22 4 q9 41 rfl rfl) _ _
     (@Tropic.spot_intro q6 q22 6 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 7 _ 41 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q40 q15 _ q75 q76))) :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q89) _ q94 :);
     have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 4 q9 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) q8 q78 _ q95 (@Tropic.checked q6 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
     have q98 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ _ q81 (Tropic.Step.cost_ub _ _ q97) q85 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q80 _
     (Tropic.Mag.plus _ _ _ _ q98 _ q108) :); have q110 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ q109 (@Tropic.checked q6 q22 _ 41 rfl rfl) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q13 41 rfl rfl) (Classical.byContradiction q46) (@Tropic.Step.cmp_z q6 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) s')) q110 :);
     have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.ofUnit q6 q22 _ _ (@Tropic.Mag.ofMul q6 q22 q9 _ (Tropic.spot_intro q6 q22 4 q9 41 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 6 _ 41 rfl rfl) _ _
     (@Tropic.spot_intro q6 q22 7 _ 41 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q40 q15 _ q75 q76))) :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q112) _ q94 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 4 q9 41 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 q7 41 rfl rfl) q8 q78 _ q113 (@Tropic.checked q6 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :) :); have q117 := (fun (q4 : Tropic.Cmp q6
     (Scale.v G) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q4) (Classical.byContradiction q115) :); have q121 := (fun (q118 : Tropic.Cmp q6 q40 q18 q7) =>
     have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 3 q2 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q117) (@Tropic.Mag.forceMark q6 q22 _ _ _
     (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ (@Tropic.Mag.plus q6 q22 _ _ q80 _ (@Tropic.Mag.weak q6 q22 _ q40 q18 _ (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) q7 _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) q118 q85
     (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q22 _ 41 rfl rfl)) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) _ _ (Tropic.spot_intro q6 q22 3 q2 41 rfl rfl) q117
     (@Tropic.Step.cmp_z q6 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) s')) _ q119 (@Tropic.checked q6 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Mag.weak _ _ _ q40 _ _
     (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ _ q81 (Tropic.Step.cost_ub _ _ q121) q85 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q123 := (Tropic.Mag.plus _ _ _ _ q80 _ (Tropic.Mag.plus _ _ _ _ q122 _ q108) :);
     have q124 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q18 41 rfl rfl) _ q123 (@Tropic.checked q6 q22 _ 41 rfl rfl) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 3 q2 41 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 1 q7 41 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q117) q124 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 q2 41 rfl rfl) q117
     (@Tropic.Step.cmp_z q6 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) s')) _ q125 (@Tropic.checked q6 q22 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :)
   exact Classical.byContradiction q127)

set_option maxHeartbeats 4000000 in
/-- Detecting a slope from linear envelopes by iteration. -/
theorem slope_upper {f : ℕˢ → G.R} (hG : g ≤ G)
    (cm : g.Mod c)
    (bound : ∀ n : ℕˢ, g.Mod n →
      (f n).val ≤ₐ[g.v] (f 0).val + n*a + c)
    (step : ∀ n : ℕˢ, g.Mod n →
      (f n).val + x ≤ₐ[g.v] (f (n+1)).val)
    (lf : Legal f) :
    x ≤ₐ[g.v] a := by
  by_contra bad
  let r := (|c|+1)/(x-a)
  have p : 0 ≤ r := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := |c| + 1
                                  let q3 := x - a
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := max (x - a) 0
                                  let q7 := Tropic.Step.one q5
                                  let q8 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q3) (Tropic.fork q5 1 (fun h => q3) fun h => q6)) (Tropic.fork q5 3
                                                                    (fun h => Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) (Tropic.fork q5 4 (fun h => Tropic.Step.zero q5) fun h => Tropic.Op.neg q5 c))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                    (fun h => c) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 |c| c) fun h => |c|)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 |c| (Tropic.Op.neg q5 c)) (Tropic.fork q5 10 (fun h => q7) fun h => q2))) }
                                  have q9 := Tropic.spot_intro q5 q8 0 (Tropic.Op.sub q5 q6 q3) 23 rfl rfl
                                  have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2 q6 23 rfl rfl) (Tropic.Op.subRow q5 q6 q3)
                                  have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 4 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 2 q6 23 rfl rfl)
                                    (@Tropic.Op.subRow q5 q6 _))
                                  have q12 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                  have q13 := Tropic.spot_intro q5 q8 4 (Tropic.Step.zero q5) 23 rfl rfl
                                  have q14 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                  have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 (Tropic.Step.of_zero _ _ false q14)
                                  have q16 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 23 4)) q15
                                  have q24 := fun (q22 : ¬Tropic.Cmp q5 (Scale.v g) q7 q6) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q6) (Iff.refl (¬AlmostLE (Scale.v g) x a)) bad (@Iff.mpr _ _ (@Iff.refl _) q22)
                                  have q27 := fun (q25 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q25)
                                  have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27
                                  have q30 := fun (q17 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q6 q3)) => have q18 := (Tropic.Op.maxComp q5 q3 (Tropic.Step.zero q5) q17 :); have q19 := (Tropic.Lin.ofGood _ _ false q6 false _ _
                                    (@Tropic.spot_intro q5 q8 3 _ 23 rfl rfl) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q13 rfl) (Tropic.Pack.spot
                                    (Nat.pow 23 3)) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q8 _ q6 _ q11) _ q20 :);
                                    (Tropic.Lin.finish q5 q8 false q6 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q8 2 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
                                       (Nat.pow 23 3)))) q21 0 (@Tropic.checked q5 q8 _ 23 rfl rfl) q28 :)
                                  have q31 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q30)
                                  have q32 := Tropic.Lin.ofGood _ _ true q3 false _ _ (@Tropic.spot_intro q5 q8 3 _ 23 rfl rfl) (Tropic.Op.maxY q5 q3 (Tropic.Step.zero q5))
                                  have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 q31) (Tropic.Pack.spot (Nat.pow 23 3)) q32
                                  have q36 := Tropic.spot_intro q5 q8 5 (Tropic.Op.neg q5 c) 23 rfl rfl
                                  have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ (Tropic.spot_intro q5 q8 6 c 23 rfl rfl) _ _ q13 (Tropic.Op.negRow q5 c)
                                  have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 7 _ 23 rfl rfl) c _ (Tropic.spot_intro q5 q8 6 c 23 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q8 8 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ c)))
                                  have q39 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 8 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 10 q7 23 rfl rfl) q2 _
                                    (@Tropic.spot_intro q5 q8 11 q2 23 rfl rfl) rfl)) 2
                                  have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 9 _ 23 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q5 q8 8 _ 23 rfl rfl)
                                    (@Tropic.Op.subRow q5 _ _))) _ q39
                                  have q41 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40)
                                  have q42 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q13 (Tropic.Step.of_zero _ _ false q14)
                                  have q43 := Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.spot (Nat.pow 23 4)) q42
                                  have q44 := Tropic.spot_intro q5 q8 7 (Tropic.Op.sub q5 |c| c) 23 rfl rfl
                                  have q45 := Tropic.Lin.ofGood _ _ true q7 false _ _ q44 (Tropic.Op.maxX q5 c (Tropic.Op.neg q5 c))
                                  have q48 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q8 9 _ 23 rfl rfl) (Tropic.Op.maxY q5 c (Tropic.Op.neg q5 c))
                                  have q52 := fun (q35 : ¬Tropic.Good q5 true false q2) => have q46 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (Tropic.spot_intro q5 q8 11 q2 23 rfl rfl) (Tropic.Step.sign_cover _ _ q35) :);
                                    have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q46 2 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q48 _ q47 :);
                                    have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q45 _ q49 :);
                                    (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q5 q8 10 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) 2))) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) 2))))
                                       (Tropic.Lin.plus _ _ _ _ _ q43 _ q50) 1 (@Tropic.checked q5 q8 _ 23 rfl rfl) (Tropic.Step.pos_one q5) :)
                                  have q55 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                    (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3))))
                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) 23 rfl rfl
                                  have q57 := fun (q1 : ¬0 ≤ q2 / q3) => have q54 := (fun (q34 : Tropic.Good q5 true false q3) => have q53 := (Tropic.Step.prod_sign q5 q2 (Tropic.Op.inv q5 q3) (q2 / q3)
                                    (Tropic.Op.divRow q5 q2 q3) false false (Classical.byContradiction q52) (@Iff.mpr _ _ (@Tropic.Step.inv_good q5 q3 _ rfl _ _) q34) :); (q1 q53 :) :);
                                    (Tropic.Lin.finish q5 q8 true q3 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q8 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q33) 0 q55 q54 :)
                                  exact Classical.byContradiction q57)
  have m : g.Mod r := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := |c| + 1
                                    let q3 := x - a
                                    let q4 := q2 / q3
                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                    let q8 := Tropic.Step.two q7
                                    let q10 := Tropic.Step.one q7
                                    have q12 := fun (q9 : Tropic.Good q7 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                    have q14 := Tropic.Step.inv_good q7 q3 (Tropic.Op.inv q7 q3) rfl false false
                                    let q17 := Tropic.Op.neg q7 c
                                    let q18 := Tropic.Op.sub q7 |c| q17
                                    let q19 := max (x - a) 0
                                    let q20 := Tropic.Op.sub q7 q19 q3
                                    let q21 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => c) (Tropic.fork q7 1 (fun h => q2) fun h => q18)) (Tropic.fork q7 4 (Tropic.fork q7 3
                                                                       (fun h => q10) fun h => q4) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Op.inv q7 q3))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q19) (Tropic.fork q7 8
                                      (fun h => q20) fun h => Tropic.Op.sub q7 q19 (Tropic.Step.zero q7))) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.zero q7) fun h => q17) (Tropic.fork q7 12 (fun h =>
                                      Tropic.Op.sub q7 |c| c) fun h => |c|))) }
                                    have q22 := Tropic.spot_intro q7 q21 6 (Tropic.Op.inv q7 q3) 17 rfl rfl
                                    have q23 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q7 q3)
                                    have q34 := fun (q32 : ¬Tropic.Cmp q7 (Scale.v g) q10 q19) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q19) (Iff.refl (¬AlmostLE (Scale.v g) x a)) bad (@Iff.mpr _ _ (@Iff.refl _) q32)
                                    have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q19 17 rfl rfl) (Classical.byContradiction q34) q12 (Tropic.Mag.rootMark q7 (Scale.v g))
                                    have q38 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q20 _ (@Tropic.spot_intro q7 q21 8 q20 17 rfl rfl) q3 _ (Tropic.spot_intro q7 q21 5 q3 17 rfl rfl) q19 _
                                      (Tropic.spot_intro q7 q21 7 q19 17 rfl rfl) (@Tropic.Op.subRow q7 q19 q3)))
                                    have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q12
                                    have q43 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 9 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 10 _ 17 rfl rfl) q19 _
                                      (Tropic.spot_intro q7 q21 7 q19 17 rfl rfl) (@Tropic.Op.subRow q7 q19 _)))
                                    have q44 := Tropic.spot_intro q7 q21 10 (Tropic.Step.zero q7) 17 rfl rfl
                                    have q45 := Tropic.Lin.ofGood _ _ false q19 false _ _ q44 rfl
                                    have q50 := fun (q42 : ¬Tropic.Good q7 false false q20) => have q46 := (Tropic.Op.maxComp q7 q3 (Tropic.Step.zero q7) q42 :); have q47 := (Tropic.Lin.ofGood _ _ false q19 false _ _
                                      (@Tropic.spot_intro q7 q21 9 _ 17 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 10)) q45 (Tropic.Pack.spot (Nat.pow 17 9)) q47 :);
                                      (Tropic.Lin.finish q7 q21 false q19 false (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q7 q21 7 q19 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot
                                         (Nat.pow 17 9)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0 (@Tropic.checked q7 q21 _ 17 rfl rfl) q41 :)
                                    have q52 := fun (q40 : Tropic.Cmp q7 q8 q19 q20) => Tropic.Step.cmp_link _ _ _ _ q40 q41 (Classical.byContradiction q50)
                                    have q53 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 8 q20 17 rfl rfl) q52
                                    have q56 := fun (q37 : ¬Tropic.Cmp q7 q8 q19 q3) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 5 q3 17 rfl rfl) q37 :); have q54 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.spot (Nat.pow 17 5)) q39 (Tropic.Pack.spot (Nat.pow 17 8)) q53 :);
                                      (Tropic.Lin.finish q7 q21 false q19 false (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q7 q21 7 q19 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                                         (Nat.pow 17 8)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q54) 0 (@Tropic.checked q7 q21 _ 17 rfl rfl) q41 :)
                                    have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 7 q19 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 5 q3 17 rfl rfl) (Classical.byContradiction q56) q41 (Tropic.Mag.twoMark q7 (Scale.v g))
                                    have q59 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 17 7)))))))) 17 rfl rfl
                                    have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 11 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) _ _ q44 (Tropic.Op.negRow q7 c)
                                    have q64 := Tropic.spot_intro q7 q21 12 (Tropic.Op.sub q7 |c| c) 17 rfl rfl
                                    have q65 := Tropic.Lin.radd _ _ _ _ q64 _ _ (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 13 (|c|) 17 rfl rfl) (Tropic.Op.subRow q7 (|c|) c)
                                    have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 2 q18 17 rfl rfl) q17 _ (Tropic.spot_intro q7 q21 11 q17 17 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q21 13 (|c|) 17 rfl rfl) (@Tropic.Op.subRow q7 _ q17)))
                                    have q67 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q66)
                                    have q68 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                    have q69 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q44 (Tropic.Step.of_zero _ _ false q68)
                                    have q70 := Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot (Nat.pow 17 10)) q69
                                    have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 2 q18 17 rfl rfl) q17 _ (Tropic.spot_intro q7 q21 11 q17 17 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q21 13 (|c|) 17 rfl rfl) (@Tropic.Op.subRow q7 _ q17))) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (Tropic.spot_intro q7 q21 13 (|c|) 17 rfl rfl) q10 _
                                      (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) q2 _ (Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) rfl))
                                    have q76 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q75)
                                    have q77 := Tropic.Lin.plus _ _ _ _ _ q76 (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q44 rfl)
                                    have q103 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 17 2)))))) 17 rfl rfl
                                    have q105 := fun (q1 : ¬Scale.Mod g q4) => have q16 := (fun (q13 : Tropic.Good q7 false false q3) => have q15 := (Tropic.Step.prod_right _ q2 _ q4 (Tropic.Op.divRow q7 q2 q3) (Iff.mpr q14 q13) :);
                                      (Tropic.Step.cmp_z q7 (Scale.v g) q4 q10 q1 q15 :) :); have q24 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q21 5 q3 17 rfl rfl) _ _ q22 q23 q16 :); have q25 := (Tropic.Mag.ofUnit _ _
                                      (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q24) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofMul q7 q21 q2 _
                                      (@Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) _ _ q22 q4 _ (@Tropic.spot_intro q7 q21 4 q4 17 rfl rfl) (Tropic.Op.divRow q7 q2 q3) (@Tropic.Step.cmp_z q7 _ q4 q10 q1))) :);
                                      have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 3 q10 17 rfl rfl))) _ q26 :); have q30 := (fun
                                      (q28 : Tropic.Good q7 false false q2) => have q29 := (Tropic.Step.prod_left q7 q2 (Tropic.Op.inv q7 q3) q4 (Tropic.Op.divRow q7 q2 q3) q28 :); (Tropic.Step.cmp_z q7 (Scale.v g) q4 q10 q1 q29 :) :);
                                      have q61 := (fun (q5 : Tropic.Cmp q7 q8 q2 c) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) cm
                                      (Tropic.Step.cmp_link _ _ _ _ q5 q30) (Tropic.Mag.rootMark q7 (Scale.v g)) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) q5 q30 (Tropic.Mag.twoMark q7 (Scale.v g)) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q35) _
                                      (Tropic.Mag.plus _ _ _ _ q36 _ q57) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 4 q4 17 rfl rfl) q1 q12 _
                                      (Tropic.Mag.plus _ _ _ _ q27 _ q58) q59 :); (Tropic.Mag.finish _ _ q60 :) :); have q81 := (fun (q78 : Tropic.Cmp q7 q8 q2 q10) => have q79 := (Tropic.Mag.plus _ _ _ _ q27 _
                                      (@Tropic.Mag.plus q7 q21 _ _ q35 _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.weak q7 q21 _ q8 q2 _ (Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) q10 _ (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) q78 q30
                                      (Tropic.Mag.twoMark q7 (Scale.v g))) _ q57)) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 4 q4 17 rfl rfl) q1 q12 _ q79
                                      (@Tropic.checked q7 q21 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 3 q10 17 rfl rfl) q81 :);
                                      have q83 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) q61 :); have q88 := (fun (q74 : ¬Tropic.Cmp q7 q8 q2 q18) =>
                                      have q84 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 2 q18 17 rfl rfl) q74 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q83
                                      (Tropic.Pack.spot (Nat.pow 17 2)) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q82 _ q85 :); (Tropic.Lin.finish q7 q21 false q2 false (Tropic.Pack.spot (Nat.pow 17 1))
                                      (Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 0)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 11)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
                                      (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q86) 0 (@Tropic.checked q7 q21 _ 17 rfl rfl) q30 :) :); have q90 := (fun (q73 : ¬Tropic.Good q7 false false
                                      (Tropic.Op.sub q7 |c| c)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q30 (Tropic.Op.maxComp q7 c q17 q73) :); have q91 := (Tropic.Step.of_zero _ _ true
                                      (Classical.byContradiction q90) :); have q96 := (fun (q93 : Tropic.Good q7 true true q18) => have q94 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q7 c q17) q93 :); (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q88) q30 q94 :) :); have q98 := (fun (q62 : ¬Tropic.Promo q7 true q18 c) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) q62 :);
                                      have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q71 2 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))
                                      (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q64 q91) :); (Tropic.Lin.finish q7 q21 true q18 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q7 q21 2 q18 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))))) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q92) 0
                                      (@Tropic.checked q7 q21 _ 17 rfl rfl) q96 :) :); have q99 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98) :); have q100 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q88) q30 :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q18 17 rfl rfl)
                                      (Classical.byContradiction q88) q30 (Tropic.Mag.rootMark q7 q8) :); have q102 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 2 q18 17 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) q99 q100 (Tropic.Mag.rootMark q7 q8) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 c 17 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q21 1 q2 17 rfl rfl) q61 (Tropic.Step.cmp_link _ q8 _ _ q99 q100) _ (Tropic.Mag.plus _ _ _ _ q101 _ q102) q103 :); (Tropic.Mag.finish _ _ q104 :)
                                    exact Classical.byContradiction q105)
  obtain ⟨n, l, u⟩ : ∃ n : ℕˢ, r ≤ n ∧ (n : ℝˢ) < r + 1 := by
    (suffices q0 : ∀ {x16 : ℝ}, ∀ {x17 : ℝ}, ∀ {x18 : ℝ}, (@LE.le ℝ _ 0 (@HDiv.hDiv ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x16) 1) (x17 - x18))) → @Exists ℕ (fun (n : ℕ) => @And (@LE.le ℝ _
       (@HDiv.hDiv ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x16) 1) (x17 - x18)) (Nat.cast n)) (@LT.lt ℝ _ (Nat.cast n) (@HAdd.hAdd ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x16) 1) (x17 - x18)) 1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q10 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (|c| + 1) (x - a)
        have q11 := @internal_abs ℝ Real.linearOrder Real.instAddGroup c
        have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q12 c q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ q13 (@Transfer.Prog.models_empty q12) q14 :);
          have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q15 (@Transfer.tr_std q12 Type ℝ) :); (Transfer.doneBase q12 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℝ) q17 :)
        have q68 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q66 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 c q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|c|) _ (fun i => |q2 i|) (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q11 _ _ q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _
          (fun i => 1) q22 (@Transfer.tr_std q1 ℝ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (|c|) 1) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|c| + 1) _ (fun i =>
          |q2 i| + 1) (@Transfer.Prog.models_empty q1) q24 :); have q64 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 x q5) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q5 (@Transfer.Prog.models_empty q1) q6 :);
          have q62 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 a q7) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q7 q26 q8 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub x a) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x - a) _ (fun i => q5 i - q7 i) q25 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i =>
          (|q2 i| + 1) / (q5 i - q7 i)) q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q29) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q61 := (fun (q32 : Reidx q1)
          (q33 : ∀ (i : ShelfModel.Sample), 0 ≤ (|q2 (q32.run i)| + 1) / (q5 (q32.run i) - q7 (q32.run i))) => have q57 := (fun (q34 : Obj.El (fixed ℕ)) (q35 : Reidx q32.stage) (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q35.stage q34 q36) =>
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ c _ (fun i => q2 (q32.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q32) q35) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q19) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|c|) _ (fun i => |q2 (q32.run (q35.run i))|) (@Transfer.Prog.models_empty q35.stage) (Transfer.rep_rewrite _ _ _ q11 _ _ q39) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q40 (@Transfer.tr_std q35.stage ℝ 1) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (|c|) 1) _ q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|c| + 1) _ (fun i => |q2 (q32.run (q35.run i))| + 1) (@Transfer.Prog.models_empty q35.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _
          (fun i => q5 (q32.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q6 q32) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q7 (q32.run (q35.run i))) q44 (Rep.reidx
          (Rep.reidx q8 q32) q35) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub x a) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x - a) _ (fun i => q5 (q32.run
          (q35.run i)) - q7 (q32.run (q35.run i))) q43 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i => (|q2 (q32.run (q35.run i))| + 1) / (q5 (q32.run (q35.run i)) - q7 (q32.run (q35.run i))))
          (@Transfer.Prog.models_empty q35.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q47) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ q36 (@Transfer.Prog.models_empty q35.stage) q37 :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast q34) _ (fun i => Nat.cast (q36 i)) q48 q50 :);
          have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast q34) _ (fun i => Nat.cast (q36 i)) (@Transfer.Prog.models_empty q35.stage) q50 :);
          have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd r 1) _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q48 (@Transfer.tr_std q35.stage ℝ 1)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ (r + 1) _ (fun i => (|q2 (q32.run (q35.run i))| + 1) / (q5 (q32.run (q35.run i)) - q7 (q32.run (q35.run i))) + 1) q53 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q55 :);
          (Transfer.tr_and _ _ _ _ q52 q56 :) :); have q58 := (@Transfer.tr_ex q32.stage (fixed ℕ) (fun i => ℕ) (fun n => r ≤ hnatCast n ∧ hnatCast n < r + 1) (fun i n => (|q2 (q32.run i)| + 1) / (q5 (q32.run i) - q7
          (q32.run i)) ≤ Nat.cast n ∧ Nat.cast n < (|q2 (q32.run i)| + 1) / (q5 (q32.run i) - q7 (q32.run i)) + 1) (@Transfer.tr_std q32.stage Type ℕ) q57 :); have q60 := (Transfer.finish _ _ q58 (fun (q59 : ShelfModel.Sample) => q0
          (q33 q59)) :); (Transfer.doneBase q32.stage _ q60 :) :); (Transfer.dischargeProof _ _ _ p _ q31 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q66 :)
        exact Transfer.doneClose _ _ q68); clear a c x slope_upper cm bound step bad r p m; intro c x a p); exact ⟨_,Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
  have nm : g.Mod n := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast n
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           let q10 := Tropic.Step.two q5
                           let q11 := r + 1
                           let q12 := Tropic.Op.sub q5 q11 q2
                           let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => r) (Tropic.fork q5 3 (fun h => q11) fun h => q12)) }
                           have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 r 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) (Tropic.Op.subRow q5 q11 q2)
                           have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                           have q25 := fun (q23 : ¬Tropic.Good q5 true false q12) => Iff.mp (Tropic.Op.ltNot q5 q2 q11) u (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q11 q2) (@Tropic.Step.sign_cover q5 q12 q23))
                           have q26 := Tropic.Lin.ofGood q5 q13 true q2 false q12 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) (Classical.byContradiction q25)
                           have q36 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                           have q38 := fun (q1 : ¬Scale.Mod g q2) => have q19 := (fun (q17 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q13 _ _ q6 _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q2 _
                             (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q17
                             (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q13 _ 11 rfl rfl)) :); have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q19 :);
                             have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q20 :); have q30 := (fun (q28 : Tropic.Good q5 true true q2) =>
                             have q29 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast n) q28 :); (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1 q29 :) :); have q32 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 r) =>
                             have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 2 r 11 rfl rfl) q9 :); have q27 := (Tropic.Lin.plus q5 q13 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q22
                             (Tropic.Pack.spot (Nat.pow 11 4)) q26 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q27) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q30 :) :);
                             have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 r 11 rfl rfl) _ _
                             (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) m q33 (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _
                             (Tropic.spot_intro q5 q13 2 r 11 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :)
                           exact Classical.byContradiction q38)
  have h := telescope_nat hG nm (x:=x) (fun i hi => step i (by
    have : 0 ≤ (i : ℝˢ) ∧ (i : ℝˢ) ≤ n := by (suffices q0 : ∀ (x22 : ℕ), ∀ (x23 : ℕ), (x22 < x23) → @And (@LE.le ℝ _ 0 (Nat.cast x22)) (@LE.le ℝ _ (Nat.cast x22) (Nat.cast x23)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 0) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                   have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast i) _ (fun i =>
                                                   Nat.cast (q2 (q9.run i))) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                   (hnatCast i) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4
                                                   (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q17 :);
                                                   have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q9.run i))) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                   ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q10 q21) :); have q23 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q20) q22 :);
                                                   (Transfer.doneBase q9.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ hi _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
                                                 exact Transfer.doneClose _ _ q29); clear n l u nm i hi; intro i n hi); exact_mod_cast And.intro i.zero_le hi.le
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast i
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := Tropic.Step.two q5
     let q11 := r + 1
     let q12 : (Hy ℝ) := hnatCast n
     let q13 := Tropic.Op.sub q5 q11 q12
     let q14 := Tropic.Op.sub q5 q2 q12
     let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => r)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q11) fun h => q13) (Tropic.fork q5 5
       (fun h => q12) fun h => q14)) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 4 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q11 15 rfl rfl) (Tropic.Op.subRow q5 q11 q12)
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 q12)
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ r _ (@Tropic.spot_intro q5 _ 2 r 15 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) rfl) _ q18
     have q22 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
     have q30 := fun (q28 : ¬Tropic.Good q5 true false q13) => Iff.mp (Tropic.Op.ltNot q5 q12 q11) u (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q11 q12) (@Tropic.Step.sign_cover q5 q13 q28))
     have q31 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q15 4 q13 15 rfl rfl) (Classical.byContradiction q30)
     have q32 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q2 q12) (And.right this)
     have q33 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q15 6 q14 15 rfl rfl) q32
     have q34 := Tropic.Lin.plus q5 q15 true q2 (Tropic.Pack.spot (Nat.pow 15 4)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q33
     have q44 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
     have q46 := fun (q1 : ¬Scale.Mod g q2) => have q24 := (fun (q20 : Tropic.Cmp q5 q10 q2 q6) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 15 rfl rfl) q20
       (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofSmall q5 q15 true q2 true q6 (Tropic.Pack.spot (Nat.pow 15 0))
       (Tropic.spot_intro q5 q15 0 q6 15 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus q5 q15 true q2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Lin.ofZero _ _ true q2 _ q19)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q25 :); have q38 := (fun (q36 : Tropic.Good q5 true true q2) => have q37 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast i) q36 :); (Tropic.Step.cmp_z q5
       (Scale.v g) q2 q6 q1 q37 :) :); have q40 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 r) => have q27 := (Tropic.Lin.ofSmall q5 q15 true q2 true r (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 r 15 rfl rfl) q9 :);
       have q35 := (Tropic.Lin.plus q5 q15 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q27 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q34 :);
       (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
       (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
       (Tropic.Lin.plus _ _ _ _ _ q26 _ q35) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q38 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) :);
       have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 r 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 15 rfl rfl) m q41 (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 r 15 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
       have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q44 :); (Tropic.Mag.finish _ _ q45 :)
     exact Classical.byContradiction q46))) lf
  have : 0 < x-a := by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := x - a
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        let q5 := max (x - a) 0
                        let q6 := Tropic.Step.zero q4
                        let q7 := Tropic.Op.sub q4 q5 q6
                        let q8 := Tropic.Op.sub q4 q5 q2
                        let q9 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => q8) fun h => q2)) }
                        have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q5 11 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
                        have q11 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q10)
                        have q12 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q4 q9 1 q6 11 rfl rfl) rfl
                        have q16 := fun (q14 : ¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) q5) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q5) (Iff.refl (¬AlmostLE (Scale.v g) x a)) bad (@Iff.mpr _ _ (@Iff.refl _) q14)
                        have q17 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h))
                        have q19 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (@Tropic.spot_intro q4 q9 3 q8 11 rfl rfl) q2 _ (@Tropic.spot_intro q4 q9 4 q2 11 rfl rfl) q5 _
                          (Tropic.spot_intro q4 q9 2 q5 11 rfl rfl) (@Tropic.Op.subRow q4 q5 q2)) _ (Tropic.Lin.rzNeg _ _ _ q10))
                        have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
                        have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q9 1 q6 11 rfl rfl) q20
                        have q22 := Tropic.Lin.plus q4 q9 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) q19
                          (Tropic.Pack.spot (Nat.pow 11 1)) q21
                        have q42 := fun (q1 : ¬0 < q2) => have q25 := (fun (q23 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q6 q2) q23) :); have q26 := (Tropic.Lin.ofGood q4 q9 true q7 true q2 (Tropic.Pack.spot
                          (Nat.pow 11 4)) (Tropic.spot_intro q4 q9 4 q2 11 rfl rfl) (Classical.byContradiction q25) :); have q36 := (fun (q18 : ¬Tropic.Good q4 false false q7) => have q28 := (fun (q27 : ¬Tropic.Good q4 false false q8) =>
                          q18 (Tropic.Op.maxComp q4 q2 q6 q27) :); have q29 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q28) :); have q30 := (Tropic.Lin.ofGood q4 q9 true q7 true q8 (Tropic.Pack.spot (Nat.pow 11 3))
                          (Tropic.spot_intro q4 q9 3 q8 11 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q30 :);
                          have q34 := (fun (q32 : Tropic.Good q4 true true q7) => have q33 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q2 q6) q32 :); (q18 q33 :) :); (Tropic.Lin.finish q4 q9 true q7 true (Tropic.Pack.spot
                          (Nat.pow 11 0)) (Tropic.spot_intro q4 q9 0 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                          (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                          (Tropic.Lin.plus _ _ _ _ _ q22 _ q31) 0 (@Tropic.checked q4 q9 _ 11 rfl rfl) q34 :) :); have q38 := (fun (q13 : Tropic.Cmp q4 (Tropic.Step.two q4) q5 q7) => Tropic.Step.cmp_link _ _ _ _ q13 q17
                          (Classical.byContradiction q36) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 0 q7 11 rfl rfl) q38 :); have q40 := (@Tropic.Lin.plus.{0} q4 q9 false q5 (Tropic.Pack.spot
                          (Nat.pow 11 1)) q12 (Tropic.Pack.spot (Nat.pow 11 0)) q39 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q40) 0
                                                                                           (@Tropic.checked q4 q9 _ 11 rfl rfl) q17 :)
                        exact Classical.byContradiction q42)
  have : c+1 ≤ n*x - n*a := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := fixed ℝ
                                let q3 : (Hy ℝ) := hnatCast n
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
                                have q6 := And.right (@Cash.Rules.abs_rule (Obj.El q2) q5 c)
                                have q7 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 c) q7
                                have q9 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |c| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (|c|)) q8 q9
                                have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (And.left q6)
                                let q13 := x - a
                                let q14 := q13⁻¹
                                have q16 := fun (q12 : 0 < q14) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q14 _ _ _ _ (@Cash.Proof.normAtom _ _ q14) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                  (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q12
                                let q18 := Cash.Proof.pre a 1 Cash.Proof.eps
                                have q19 := @Cash.Proof.cLeaf (Obj.El q2) q5 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q20 := Cash.Proof.pre x 1 Cash.Proof.eps
                                have q21 := @Cash.Proof.cLeaf (Obj.El q2) q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q19 q21 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ x a _ _ _ (@Cash.Proof.normAtom _ _ x) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                                  (@Cash.Proof.ajs _ _ _ _)) q22
                                have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q23 (@Cash.Proof.azl _ _ _)
                                have q26 := fun (q17 : q13 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q17
                                have q27 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 q13)
                                let q29 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                                have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q31 := @Cash.Proof.cLeaf (Obj.El q2) q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 a) q31
                                have q33 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 x) q32 q33
                                have q35 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20))
                                have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q34 q30 q35) this
                                have q37 := @Cash.Proof.cLeaf (Obj.El q2) q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q38 := Cash.Proof.both _ _ _ _ _ _ _ q31 q37 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q40 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.ge q29) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q28 q36 q38)
                                have q41 := Or.resolve_right (Or.imp q16 q26 (And.left (And.right q27))) q40
                                let q42 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                have q43 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q42)
                                have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
                                have q45 := Cash.Proof.preL (|c|) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q42)
                                have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                let q47 := Cash.Proof.pre |c| 1 q42
                                let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                have q49 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 q42)) q48
                                have q50 := Cash.Proof.hmul _ _ _ _ _ q11 q41 (Cash.Proof.mulL _ _ _ _ _ _ q44 q46 q49)
                                have q53 := fun (q51 : q13 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q51
                                have q55 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q42)
                                have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
                                have q57 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q42)
                                have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                let q59 := Cash.Proof.pre a 1 q42
                                let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                let q61 := Cash.Proof.pre x 1 q42
                                let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                have q63 := Cash.Proof.mulL _ _ _ _ _ _ q56 q58 (@Cash.Proof.ajs (Obj.El q2) q5 q60 q62)
                                have q64 := Cash.Proof.normMul _ _ _ _ _ q34 (@Cash.Proof.normAtom (Obj.El q2) q5 q14) q63
                                have q65 := @Cash.Proof.cLeaf (Obj.El q2) q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q66 := @Cash.Proof.cLeaf (Obj.El q2) q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                                let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                have q69 := @Cash.Proof.both (Obj.El q2) _ q62 q60 q67 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q65 q66 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q5) (Cash.Proof.normNeg _ _ _ q64 q69) (@Cash.Proof.right0 _ _ q67 q68 _ _ _ (@Cash.Proof.aj _ _ _ q67) (@Cash.Proof.aj _ _ _ q68))
                                have q72 := fun (q54 : q13 * q14 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q70 q54
                                have q73 := Or.imp q53 q72 (And.right (And.right (And.right q27)))
                                have q76 := fun (q74 : Cash.Proof.Holds Cash.Proof.Kind.eq q29) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q29 _ _ q74 q36 q38)
                                have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q59) (@Eq.refl Bool true)
                                have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q61) (@Eq.refl Bool true)
                                let q80 : (Obj.El q2) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
                                let q81 : (Obj.El q2) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                let q82 := Cash.Proof.node q80 q62
                                have q83 := @Cash.Proof.mulL (Obj.El q2) _ q81 q67 q80 q80 q62 q82 q78 q79 (@Cash.Proof.aj (Obj.El q2) q5 q80 q62)
                                have q84 := Cash.Proof.mulL _ _ _ _ _ _ q83 q77 (@Cash.Proof.aj (Obj.El q2) q5 q82 q60)
                                have q85 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q73 q76) q84
                                have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q42) rfl
                                have q87 := Cash.Proof.preB q14 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
                                have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL x _ _ _ 1 q87) rfl
                                let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                let q90 := Cash.Proof.pre q14 2 Cash.Proof.eps
                                let q91 := Cash.Proof.pre x 1 q90
                                let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q91
                                have q93 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.aj (Obj.El q2) q5 q89 q92)
                                have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q87) rfl
                                let q95 := Cash.Proof.node q89 q92
                                let q96 := Cash.Proof.pre a 1 q90
                                let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                                have q98 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.ajs (Obj.El q2) q5 q95 q97)
                                have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q47) (@Eq.refl Bool true)
                                have q100 := Cash.Proof.preL x _ _ _ 1 (Cash.Proof.preR (|c|) _ _ _ 1 q87)
                                have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 (@Eq.refl Bool true)
                                let q102 := Cash.Proof.pre |c| 1 q90
                                let q103 := Cash.Proof.pre x 1 q102
                                let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q103
                                have q105 := Cash.Proof.mulL _ _ _ _ _ _ q99 q101 (@Cash.Proof.ajs (Obj.El q2) q5 q48 q104)
                                have q106 := Cash.Proof.preL a _ _ _ 1 (Cash.Proof.preR (|c|) _ _ _ 1 q87)
                                have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                let q108 := Cash.Proof.node q104 q48
                                let q109 := Cash.Proof.pre a 1 q102
                                let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
                                have q111 := Cash.Proof.mulL _ _ _ _ _ _ q105 q107 (@Cash.Proof.aj (Obj.El q2) q5 q108 q110)
                                have q112 := Cash.Proof.mulR _ _ _ _ _ _ q98 q111 (@Cash.Proof.aj _ _ _ _)
                                have q113 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q73 q76) q112
                                have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q96) (@Eq.refl Bool true)
                                have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q42) rfl
                                have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q91) (@Eq.refl Bool true)
                                let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                                let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                                have q119 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj (Obj.El q2) q5 q117 q118)
                                let q120 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
                                let q121 := Cash.Proof.node q117 q118
                                have q122 := Cash.Proof.mulL _ _ _ _ _ _ q114 q119 (@Cash.Proof.aj (Obj.El q2) q5 q120 q121)
                                have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q109) (@Eq.refl Bool true)
                                have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q103) (@Eq.refl Bool true)
                                have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q47) (@Eq.refl Bool true)
                                let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                                have q128 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj (Obj.El q2) q5 q126 q127)
                                let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
                                have q130 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q126 q127) q129
                                have q131 := Cash.Proof.mulL _ _ _ _ _ _ q122 (Cash.Proof.mulL _ _ _ _ _ _ q128 q123 q130) (@Cash.Proof.aj _ _ _ _)
                                have q132 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q20)
                                have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                                have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) (@Cash.Proof.normAtom (Obj.El q2) q5 x) q133
                                have q135 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q18)
                                have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                have q137 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) (@Cash.Proof.normAtom (Obj.El q2) q5 a) q136
                                have q138 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q3 1 q18) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q139 := Cash.Proof.normSub _ _ _ _ _ q134 (Cash.Proof.normNeg _ _ _ q137 q138) (@Cash.Proof.aj _ _ _ _)
                                have q140 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q3 1 q20) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q141 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q3 1 q18) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q142 := Cash.Proof.both _ _ _ _ _ _ _ q140 q141 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ c _ _ q81 _ (@Cash.Proof.normAtom (Obj.El q2) q5 c) (@Cash.Proof.normOne (Obj.El q2) q5) (@Cash.Proof.ajs _ _ _ q81))
                                  (Cash.Proof.normNeg _ _ _ q139 q142) (@Cash.Proof.left1 _ _ q81 _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q81 _))
                                have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q42) rfl
                                have q146 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q42)
                                have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q146) rfl
                                have q148 := Cash.Proof.preR c _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q42)
                                have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
                                let q150 := Cash.Proof.pre q3 1 q59
                                let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 q42)
                                have q153 := Cash.Proof.mulR _ _ _ _ _ _ q147 q149 (@Cash.Proof.ajs (Obj.El q2) q5 q151 q152)
                                have q154 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q42)
                                have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q154) rfl
                                let q156 := Cash.Proof.pre q3 1 q61
                                let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q156
                                have q158 := @Cash.Proof.ajs (Obj.El q2) q5 q157 (Cash.Proof.node q152 q151)
                                have q159 := Cash.Proof.mulR _ _ _ _ _ _ q145 (Cash.Proof.mulR _ _ _ _ _ _ q155 q153 q158) (@Cash.Proof.aj _ _ q89 _)
                                have q160 := @Cash.Rules.div_rule (Obj.El q2) q5 (|c| + 1) q13
                                have q161 := Eq.trans q160 (@Cash.Proof.normMul _ _ _ q14 _ q89 _ (@Cash.Proof.normAdd _ _ _ _ _ q81 _ (@Cash.Proof.normAtom (Obj.El q2) q5 (|c|)) (@Cash.Proof.normOne (Obj.El q2) q5)
                                  (@Cash.Proof.ajs _ _ _ q81)) (@Cash.Proof.normAtom (Obj.El q2) q5 q14) (@Cash.Proof.mulL _ _ q81 _ q89 q89 q48 _ q86 q46 (@Cash.Proof.aj _ _ q89 q48)))
                                have q162 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q163 := @Cash.Proof.cLeaf (Obj.El q2) q5 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q164 := @Cash.Proof.both (Obj.El q2) _ q89 q48 q117 q127 Cash.Proof.z Cash.Proof.z Cash.Proof.z q162 q163 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q165 := @Cash.Proof.normNeg (Obj.El q2) _ ((|c| + 1) / q13) (Cash.Proof.node q89 q48) (Cash.Proof.node q117 q127) q161 q164
                                have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q165 (@Cash.Proof.right1 _ _ q117 q127 _ _ _ (@Cash.Proof.ajs _ _ _ q127) (@Cash.Proof.aj _ _ q117 _))
                                have q167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q166 l
                                let q168 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q168
                                let q170 := Cash.Proof.node q152 q127
                                have q171 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q152 q127) (@Cash.Proof.aj (Obj.El q2) q5 q170 q151)
                                let q172 := Cash.Proof.node q170 q151
                                let q173 := Cash.Proof.node q169 q157
                                have q174 := Cash.Proof.both _ _ _ _ _ _ _ q171 (@Cash.Proof.ajs (Obj.El q2) q5 q157 q169) (@Cash.Proof.aj (Obj.El q2) q5 q172 q173)
                                have q175 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.node q172 q173)
                                have q177 := @Cash.Proof.aLeaf (Obj.El q2) q5 q47 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                let q178 := Cash.Proof.leaf ⟨0, 2, 0⟩ q47
                                have q179 := Cash.Proof.right1 _ _ _ _ _ q177 (@Cash.Proof.aj (Obj.El q2) q5 q152 q178)
                                let q180 := Cash.Proof.node q152 q178
                                have q181 := Cash.Proof.left1 _ _ _ _ _ q179 (@Cash.Proof.aj (Obj.El q2) q5 q126 q180)
                                let q182 := Cash.Proof.node q126 q180
                                have q183 := Cash.Proof.right0 _ _ _ _ _ q181 (@Cash.Proof.aj (Obj.El q2) q5 q182 q151)
                                let q184 := Cash.Proof.node q169 q129
                                have q185 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q5 q129 q169) (@Cash.Proof.aj (Obj.El q2) q5 q184 q157)
                                let q186 := Cash.Proof.node q182 q151
                                let q187 := Cash.Proof.node q184 q157
                                have q188 := Cash.Proof.both _ _ _ _ _ _ _ q183 q185 (@Cash.Proof.aj (Obj.El q2) q5 q186 q187)
                                have q189 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q120 q121) (Cash.Proof.node q186 q187)
                                have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
                                have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q61) rfl
                                let q193 := Cash.Proof.node q81 q67
                                have q194 := @Cash.Proof.mulL (Obj.El q2) _ q81 q67 q81 q81 q67 q193 q191 q192 (@Cash.Proof.aj (Obj.El q2) q5 q81 q67)
                                have q195 := Cash.Proof.mulR _ _ _ _ _ _ q194 q93 (@Cash.Proof.aj (Obj.El q2) q5 q193 q95)
                                have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q59) rfl
                                have q197 := @Cash.Proof.mulR (Obj.El q2) _ q81 q89 q68 q68 q97 (Cash.Proof.node q97 q68) q196 q94 (@Cash.Proof.ajs (Obj.El q2) q5 q68 q97)
                                let q198 := Cash.Proof.node q81 q97
                                have q199 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q81 q97) (@Cash.Proof.aj (Obj.El q2) q5 q198 q67)
                                let q200 := Cash.Proof.node q198 q67
                                let q201 := Cash.Proof.node q95 q68
                                have q202 := Cash.Proof.both _ _ _ _ _ _ _ q199 (@Cash.Proof.aj (Obj.El q2) q5 q95 q68) (@Cash.Proof.aj (Obj.El q2) q5 q200 q201)
                                have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q168) rfl
                                have q204 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q61)
                                have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q204 rfl
                                let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q168
                                let q207 := Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                                have q208 := Cash.Proof.mulL _ _ _ _ _ _ q203 q205 (@Cash.Proof.aj (Obj.El q2) q5 q206 q207)
                                have q209 := @Cash.Proof.aj (Obj.El q2) q5 q108 (Cash.Proof.node q206 q207)
                                have q210 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q59)
                                have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q210 rfl
                                let q212 := Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                have q213 := Cash.Proof.mulR _ _ _ _ _ _ q107 q211 (@Cash.Proof.ajs (Obj.El q2) q5 q110 q212)
                                let q214 := Cash.Proof.node q206 q110
                                have q215 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q206 q110) (@Cash.Proof.aj (Obj.El q2) q5 q214 q207)
                                let q216 := Cash.Proof.node q108 q212
                                let q217 := Cash.Proof.node q214 q207
                                have q218 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q108 q212) q215 (@Cash.Proof.aj (Obj.El q2) q5 q216 q217)
                                have q219 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q105 q208 q209) q213 q218
                                have q220 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q195 q197 q202) q219 (@Cash.Proof.aj _ _ _ _)
                                have q221 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q73 q76) q220
                                have q222 := @Cash.Proof.cLeaf (Obj.El q2) q5 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q223 := @Cash.Proof.right1 (Obj.El q2) _ q81 q97 q120 Cash.Proof.z q81 q222 (@Cash.Proof.azr (Obj.El q2) q5 q81)
                                have q224 := @Cash.Proof.right0 (Obj.El q2) _ q198 q67 q120 q81 q193 q223 (@Cash.Proof.aj (Obj.El q2) q5 q81 q67)
                                have q225 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q226 := @Cash.Proof.cLeaf (Obj.El q2) q5 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q227 := @Cash.Proof.both (Obj.El q2) _ q117 q118 q89 q92 Cash.Proof.z Cash.Proof.z Cash.Proof.z q225 q226 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q228 := @Cash.Proof.right0 (Obj.El q2) _ q95 q68 q121 Cash.Proof.z q68 q227 (@Cash.Proof.azl (Obj.El q2) q5 q68)
                                have q229 := @Cash.Proof.both (Obj.El q2) _ q120 q121 q200 q201 q193 q68 (Cash.Proof.node q193 q68) q224 q228 (@Cash.Proof.aj (Obj.El q2) q5 q193 q68)
                                have q230 := @Cash.Proof.cLeaf (Obj.El q2) q5 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q231 := @Cash.Proof.aLeaf (Obj.El q2) q5 q47 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q232 := @Cash.Proof.left1 (Obj.El q2) _ q152 q178 q48 q127 q170 q231 (@Cash.Proof.aj (Obj.El q2) q5 q152 q127)
                                have q233 := @Cash.Proof.both (Obj.El q2) _ q126 q180 q104 q48 Cash.Proof.z q170 q170 q230 q232 (@Cash.Proof.azl (Obj.El q2) q5 q170)
                                have q234 := @Cash.Proof.cLeaf (Obj.El q2) q5 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q235 := @Cash.Proof.both (Obj.El q2) _ q182 q151 q108 q212 q170 Cash.Proof.z q170 q233 q234 (@Cash.Proof.azr (Obj.El q2) q5 q170)
                                have q236 := @Cash.Proof.cLeaf (Obj.El q2) q5 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q237 := @Cash.Proof.cLeaf (Obj.El q2) q5 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q238 := @Cash.Proof.both (Obj.El q2) _ q169 q129 q206 q110 Cash.Proof.z Cash.Proof.z Cash.Proof.z q236 q237 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q239 := @Cash.Proof.cLeaf (Obj.El q2) q5 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q240 := @Cash.Proof.both (Obj.El q2) _ q184 q157 q214 q207 Cash.Proof.z Cash.Proof.z Cash.Proof.z q238 q239 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q241 := @Cash.Proof.both (Obj.El q2) _ q186 q187 q216 q217 q170 Cash.Proof.z q170 q235 q240 (@Cash.Proof.azr (Obj.El q2) q5 q170)
                                have q242 := Cash.Proof.both _ _ _ _ _ _ _ q229 q241 (@Cash.Proof.aj _ _ _ q170)
                                have q244 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q245 := Cash.Proof.both _ _ _ _ _ _ _ q244 q65 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q246 := @Cash.Proof.both (Obj.El q2) _ q82 q60 q193 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q245 q66 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                                have q247 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.node q193 q68) q170 (Cash.Proof.node q82 q60) Cash.Proof.z q170 q246 (@Cash.Proof.azl (Obj.El q2) q5 q170)
                                have q250 := fun (q1 : ¬c + 1 ≤ q3 * x - q3 * a) => have q144 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q143 (@Cash.Proof.negLE _ _ _ _ q1) :); have q176 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                  (Cash.Proof.hmul _ _ _ _ _ q41 q144 q159) q167 (Cash.Proof.both _ _ _ _ _ _ _ q162 q174 q175) :); have q190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q113 q131) q176
                                  (Cash.Proof.left1 _ _ _ _ _ q188 q189) :); have q243 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q190 q221 q242 :); have q248 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q85 q243 q247 :);
                                  have q249 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q50 q248 (@Cash.Proof.both _ _ _ q48 q152 q127 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q163 (@Cash.Proof.azl
                                  (Obj.El q2) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q249 :)
                                exact Classical.byContradiction q250)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Step.one q3
   let q5 := Scale.R.val (f n) - (Scale.R.val (f 0) + hnatCast n * a + c)
   let q6 := max q5 0
   have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q4 q6) (@Iff.refl _) (bound _ nm)
   let q9 := Tropic.Step.two q3
   let q10 := Scale.R.val (f 0) + hnatCast n * x
   let q11 := q10 - Scale.R.val (f n)
   let q12 := max q11 0
   let q13 := Tropic.Op.sub q3 (c + 1) (hnatCast n * x - hnatCast n * a)
   let q14 : (Tropic.Basis q3) := { base := 37, env := Tropic.fork q3 8 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val (f 0)) fun h => hnatCast n * a))
                                      (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.R.val (f 0) + hnatCast n * a) fun h => c) (Tropic.fork q3 6 (fun h => Scale.R.val (f 0) + hnatCast n * a + c) (Tropic.fork q3 7 (fun h => q5) fun h =>
                                      Scale.R.val (f n))))) (Tropic.fork q3 12 (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => Tropic.Op.sub q3 q6 q5) fun h => hnatCast n * x) (Tropic.fork q3 11 (fun h => q10) fun h => q11))
     (Tropic.fork q3 14 (Tropic.fork q3 13 (fun h => Tropic.Op.sub q3 q12 q11) fun h => q12) (Tropic.fork q3 15 (fun h => c + 1) (Tropic.fork q3 16 (fun h => hnatCast n * x - hnatCast n * a) fun h => q13)))) }
   have q15 := Tropic.spot_intro q3 q14 9 (Tropic.Op.sub q3 q6 q5) 37 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q3 q14 7 q5 37 rfl rfl) _ _ (Tropic.spot_intro q3 q14 0 q6 37 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q17 := Tropic.spot_intro q3 q14 2 (Scale.R.val (f 0)) 37 rfl rfl
   have q18 := Tropic.spot_intro q3 q14 10 (hnatCast n * x) 37 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q3 q14 11 q10 37 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q10)
   have q20 := Tropic.Lin.rzNeg q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ q5 _ (@Tropic.spot_intro q3 _ 7 q5 37 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 8 _ 37 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 37 rfl rfl) rfl) _
     (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 37 rfl rfl) c _ (@Tropic.spot_intro q3 _ 5 c 37 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 37 rfl rfl) rfl)) _ q22
   have q24 := Tropic.spot_intro q3 q14 8 (Scale.R.val (f n)) 37 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q14 12 q11 37 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q3 q14 11 q10 37 rfl rfl) (Tropic.Op.subRow q3 q10 (Scale.R.val (f n)))
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 13 _ 37 rfl rfl) q11 _ (Tropic.spot_intro q3 q14 12 q11 37 rfl rfl) q12 _
     (@Tropic.spot_intro q3 q14 14 q12 37 rfl rfl) (@Tropic.Op.subRow q3 q12 q11)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 3 _ 37 rfl rfl) _ _ q18 (@Tropic.Op.subRow q3 _ _))) _
     (@Tropic.Lin.radd q3 q14 q13 _ (@Tropic.spot_intro q3 q14 17 q13 37 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 15 _ 37 rfl rfl) (@Tropic.Op.subRow q3 _ _))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 c _ (@Tropic.spot_intro q3 q14 5 c 37 rfl rfl) q4 _ (@Tropic.spot_intro q3 q14 1 q4 37 rfl rfl) _ _
     (@Tropic.spot_intro q3 q14 15 _ 37 rfl rfl) rfl)) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
   have q31 := Tropic.Lin.ofGood _ _ true q4 false _ _ q15 (Tropic.Op.maxX q3 q5 (Tropic.Step.zero q3))
   have q35 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q4 q12) (@Iff.refl _) h
   have q38 := Tropic.checked q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 1))))) 37 rfl rfl
   have q40 := fun (q34 : Tropic.Promo q3 true q4 q12) => have q36 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q37 := (Tropic.Mag.weak q3 q14 (Scale.v g) q9 q4
     (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q3 q14 1 q4 37 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro q3 q14 14 q12 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q35)
     (Tropic.Mag.twoMark q3 (Scale.v g)) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 14 q12 37 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q4 37 rfl rfl) q35 q36 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
   have q41 := Tropic.Lin.ofNotPromo q3 q14 q4 true q12 (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro q3 q14 14 q12 37 rfl rfl) q40
   have q42 := @Iff.mp _ (Tropic.Good q3 true true q13) (@Tropic.Op.leSub q3 _ _) this
   have q43 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q14 17 q13 37 rfl rfl) q42
   have q44 := Tropic.spot_intro q3 q14 13 (Tropic.Op.sub q3 q12 q11) 37 rfl rfl
   have q45 := Tropic.Lin.ofGood _ _ true q4 false _ _ q44 (Tropic.Op.maxX q3 q11 (Tropic.Step.zero q3))
   have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 13)) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q43
   have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q41 _ q46
   have q49 := fun (q8 : ¬Tropic.Cmp q3 q9 q4 q6) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q14 0 q6 37 rfl rfl) q8 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 0))) q30 (Tropic.Pack.spot (Nat.pow 37 9)) q31 :); have q33 := (Tropic.Lin.plus q3 q14 true q4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))))))) (Tropic.Lin.ofZero _ _ true q4 _ q29) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))
     (Tropic.Pack.spot (Nat.pow 37 9))) q32 :); (Tropic.Lin.finish q3 q14 true q4 true (Tropic.Pack.spot (Nat.pow 37 1)) (@Tropic.spot_intro q3 _ 1 q4 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 37 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 37 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 3)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 37 15)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q47) 0
                                                   (@Tropic.checked q3 q14 _ 37 rfl rfl) (Tropic.Step.pos_one q3) :)
   have q50 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q35)
   have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q4 37 rfl rfl) _ _ (Tropic.spot_intro q3 q14 0 q6 37 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q3 (Scale.v g))
   have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 37 rfl rfl) q7 q50 _ q51 (@Tropic.checked q3 q14 _ 37 rfl rfl)
   exact Classical.byContradiction (fun (q1 : ¬False) => Tropic.Mag.finish _ _ q52))

theorem slope_lower {f : ℕˢ → G.R} (hG : g ≤ G)
    (cm : g.Mod c)
    (bound : ∀ n : ℕˢ, g.Mod n →
      (f 0).val + n*a - c ≤ₐ[g.v] (f n).val)
    (step : ∀ n : ℕˢ, g.Mod n →
      (f (n+1)).val ≤ₐ[g.v] (f n).val + x)
    (lf : Legal f) :
    a ≤ₐ[g.v] x := by
  suffices -x ≤ₐ[g.v] -a by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := max (a - x) 0
                             let q6 := Tropic.Step.zero q4
                             let q7 := Tropic.Op.sub q4 q5 q6
                             let q8 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (-x - -a) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q5)) (Tropic.fork q4 3
                                                               (fun h => q7) (Tropic.fork q4 4 (fun h => a - x) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => a) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q5 (a - x)) fun h =>
                               q6)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => -x) fun h => -a) (Tropic.fork q4 11 (fun h => -x - -a) fun h => Tropic.Op.sub q4 (max (-x - -a) 0) (-x - -a)))) }
                             have q9 := Tropic.spot_intro q4 q8 7 (Tropic.Op.sub q4 q5 (a - x)) 27 rfl rfl
                             have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 4 (a - x) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q5 27 rfl rfl) (Tropic.Op.subRow q4 q5 (a - x))
                             have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 8 q6 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q5 27 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
                             have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                             have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 27 rfl rfl) x _ (@Tropic.spot_intro q4 _ 5 x 27 rfl rfl) a _
                               (@Tropic.spot_intro q4 _ 6 a 27 rfl rfl) (@Tropic.Op.subRow q4 a x))) _ q12
                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 9 (-x) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 8 q6 27 rfl rfl) (Tropic.Op.negRow q4 x)
                             have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 10 _ 27 rfl rfl) a _ (@Tropic.spot_intro q4 q8 6 a 27 rfl rfl) q6 _
                               (Tropic.spot_intro q4 q8 8 q6 27 rfl rfl) (@Tropic.Op.negRow q4 a)))
                             have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 11 (-x - -a) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 10 (-a) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 9 (-x) 27 rfl rfl) (Tropic.Op.subRow q4 (-x)
                               (-a))
                             have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 12 _ 27 rfl rfl) _ _ (Tropic.spot_intro q4 q8 11 (-x - -a) 27 rfl rfl) _ _
                               (@Tropic.spot_intro q4 q8 0 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                             have q18 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                             have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
                             have q20 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 8 q6 27 rfl rfl) q19
                             have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q18) (Tropic.Pack.spot (Nat.pow 27 8)) q20
                             let q24 := Tropic.Step.two q4
                             have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) (max (-x - -a) 0)) (@Iff.refl _) this
                             have q29 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q4 q8 8 q6 27 rfl rfl) rfl
                             have q33 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 27 2)) 1))) 27 rfl rfl
                             have q39 := Tropic.spot_intro q4 q8 0 (max (-x - -a) 0) 27 rfl rfl
                             have q40 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q8 12 _ 27 rfl rfl) (Tropic.Op.maxX q4 (-x - -a) q6)
                             have q51 := Tropic.spot_intro q4 q8 1 (Tropic.Step.one q4) 27 rfl rfl
                             have q54 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                             have q56 := fun (q1 : ¬AlmostLE (Scale.v g) a x) => have q26 := (fun (q25 : ¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                               have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q35 := (fun (q23 : ¬Tropic.Cmp q4 q24 q5 q7) =>
                               have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl) q23 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q29 (Tropic.Pack.spot
                               (Nat.pow 27 3)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q31 :); (Tropic.Lin.finish q4 q8 false q5 false (Tropic.Pack.spot (Nat.pow 27 2))
                               (Tropic.spot_intro q4 q8 2 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q32 0 q33 q28 :) :); have q37 := (fun (q22 : ¬Tropic.Good q4 false false
                               (Tropic.Op.sub q4 q5 (a - x))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 (Tropic.Op.maxComp q4 (a - x) q6 q22) :); have q38 := (Tropic.Step.of_zero _ _ true
                               (Classical.byContradiction q37) :); have q46 := (fun (q43 : Tropic.Good q4 true true q7) => have q44 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 (a - x) q6) q43 :); (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q35) q28 q44 :) :); have q48 := (fun (q2 : ¬Tropic.Promo q4 true q7 (max (-x - -a) 0)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))
                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q2) (Tropic.Pack.spot (Nat.pow 27 12)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                               (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q38) _ q41 :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q4 _ 3 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q42) 0
                               (@Tropic.checked q4 q8 _ 27 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q28 :);
                               have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q4 q8 2 q5 27 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q4 (Scale.v g)) :);
                               have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q8 _ _ (@Tropic.Mag.weak q4 q8 _ q24 q5 _ (Tropic.spot_intro q4 q8 2 q5 27 rfl rfl) q7 _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl)
                               (Classical.byContradiction q35) q28 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q8 _ q24 q7 _ (Tropic.spot_intro q4 q8 3 q7 27 rfl rfl) _ _ q39 q49 q50 (@Tropic.Mag.twoMark q4 _))) :);
                               have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q51 q27 (Tropic.Step.cmp_link _ q24 _ _ q49 q50) _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                             exact Classical.byContradiction q56)
  apply slope_upper (lf := by exact fun I => plot_fun fun J r x a => (Plot.app (Scale.legal_neg J) (Plot.app (lf J) a :) :)) (f:=fun n => -f n) hG cm
  · intro n m; rw [mul_neg]; (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Scale.R.val (-f 0) + -(hnatCast n * a) + c
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              let q6 := max (Scale.R.val (f 0) + hnatCast n * a - c - Scale.R.val (f n)) 0
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (@Iff.refl _) (bound _ m)
                              let q9 := Scale.R.val (-f n) - q2
                              let q10 := max q9 0
                              let q11 := Tropic.Op.sub q4 q10 (Tropic.Step.zero q4)
                              let q12 : (Tropic.Basis q4) := { base := 43, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h =>
                                                                 q11) fun h => -Scale.R.val (f n)))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val (f n)) fun h => Tropic.Step.zero q4) (Tropic.fork q4 7 (fun h => -Scale.R.val
                                                                 (f 0)) (Tropic.fork q4 8 (fun h => Scale.R.val (f 0)) fun h => -(hnatCast n * a))))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => hnatCast n * a)
                                fun h => Scale.R.val (-f 0) + -(hnatCast n * a)) (Tropic.fork q4 12 (fun h => c) (Tropic.fork q4 13 (fun h => q2) fun h => q9))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 q10 q9)
                                fun h => Scale.R.val (f 0) + hnatCast n * a) (Tropic.fork q4 17 (fun h => Scale.R.val (f 0) + hnatCast n * a - c) (Tropic.fork q4 18 (fun h => Scale.R.val (f 0) + hnatCast n * a - c - Scale.R.val (f n))
                                fun h => Tropic.Op.sub q4 q6 (Scale.R.val (f 0) + hnatCast n * a - c - Scale.R.val (f n)))))) }
                              have q13 := Tropic.spot_intro q4 q12 4 (-Scale.R.val (f n)) 43 rfl rfl
                              have q14 := Tropic.spot_intro q4 q12 5 (Scale.R.val (f n)) 43 rfl rfl
                              have q15 := Tropic.spot_intro q4 q12 6 (Tropic.Step.zero q4) 43 rfl rfl
                              have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.negRow q4 (Scale.R.val (f n)))
                              have q17 := Tropic.spot_intro q4 q12 7 (-Scale.R.val (f 0)) 43 rfl rfl
                              have q18 := Tropic.spot_intro q4 q12 8 (Scale.R.val (f 0)) 43 rfl rfl
                              have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q15 (Tropic.Op.negRow q4 (Scale.R.val (f 0)))
                              have q20 := Tropic.spot_intro q4 q12 9 (-(hnatCast n * a)) 43 rfl rfl
                              have q21 := Tropic.spot_intro q4 q12 10 (hnatCast n * a) 43 rfl rfl
                              have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q15 (Tropic.Op.negRow q4 (hnatCast n * a))
                              have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22)
                              have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 11 _ 43 rfl rfl) c _ (@Tropic.spot_intro q4 q12 12 c 43 rfl rfl) q2 _
                                (@Tropic.spot_intro q4 q12 13 q2 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q9 _ (@Tropic.spot_intro q4 q12 14 q9 43 rfl rfl) q2 _
                                (@Tropic.spot_intro q4 q12 13 q2 43 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ q2)))
                              have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ q17 _ _ q20 _ _ (@Tropic.spot_intro q4 q12 11 _ 43 rfl rfl) rfl)) _ q24
                              have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 3 q11 43 rfl rfl) _ _ q15 q10 _ (@Tropic.spot_intro q4 q12 2 q10 43 rfl rfl)
                                (@Tropic.Op.subRow q4 q10 _))) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ q18 _ _ q21 _ _ (@Tropic.spot_intro q4 q12 16 _ 43 rfl rfl) rfl))
                              have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 15 _ 43 rfl rfl) q9 _ (@Tropic.spot_intro q4 q12 14 q9 43 rfl rfl) q10 _ (@Tropic.spot_intro q4 q12 2 q10 43 rfl rfl)
                                (@Tropic.Op.subRow q4 q10 q9)) _ q26
                              have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 18 _ 43 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 q12 17 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
                                (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 19 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 18 _ 43 rfl rfl) q6 _ (@Tropic.spot_intro q4 q12 0 q6 43 rfl rfl)
                                (@Tropic.Op.subRow q4 q6 _)))
                              have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 17 _ 43 rfl rfl) c _ (@Tropic.spot_intro q4 q12 12 c 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 16 _ 43 rfl rfl)
                                (@Tropic.Op.subRow q4 _ c)) _ q28
                              have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                              have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                              have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q31) 2
                              have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q30) _ q32
                              let q36 := Tropic.Step.two q4
                              have q37 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 3 q11 43 rfl rfl) _ _ q15 q10 _ (Tropic.spot_intro q4 q12 2 q10 43 rfl rfl)
                                (@Tropic.Op.subRow q4 q10 _)))
                              have q38 := Tropic.Lin.ofGood _ _ false q10 false _ _ q15 rfl
                              have q52 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q4 q12 19 _ 43 rfl rfl) (@Tropic.Op.maxX q4 _ _)
                              have q65 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
                              have q67 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (-f n)) q2) => have q42 := (fun (q41 : ¬Tropic.Cmp q4 (Scale.v g) q5 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :);
                                have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q45 := (fun (q35 : ¬Tropic.Cmp q4 q36 q10 q11) =>
                                have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 3 q11 43 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 6)) q38 (Tropic.Pack.spot
                                (Nat.pow 43 3)) q39 :); (Tropic.Lin.finish q4 q12 false q10 false (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q4 q12 2 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6))
                                (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q12 _ 43 rfl rfl) q43 :) :); have q48 := (fun (q34 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q10 q9)) =>
                                have q46 := (Tropic.Op.maxComp q4 q9 (Tropic.Step.zero q4) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 q46 :) :); have q49 := (Tropic.Step.of_zero _ _ true
                                (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q12 15 _ 43 rfl rfl) q49 :); have q58 := (fun (q55 : Tropic.Good q4 true true q11) =>
                                have q56 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q4 q9 (Tropic.Step.zero q4)) q55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 q56 :) :); have q60 := (fun
                                (q8 : ¬Tropic.Promo q4 true q11 q6) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q6 43 rfl rfl) q8 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 43 0))) q51 (Tropic.Pack.spot (Nat.pow 43 19)) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q50 _ q53 :); (Tropic.Lin.finish q4 q12 true q11 true
                                (Tropic.Pack.spot (Nat.pow 43 3)) (@Tropic.spot_intro q4 _ 3 q11 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9))
                                (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7))
                                (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11))
                                (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
                                (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot
                                (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
                                (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 10)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 43 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))))))))
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))
                                (Tropic.Pack.spot (Nat.pow 43 19))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q54) 0 (@Tropic.checked q4 q12 _ 43 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :);
                                have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q5 43 rfl rfl) _ _
                                (Tropic.spot_intro q4 q12 2 q10 43 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _
                                (@Tropic.Mag.plus q4 q12 _ _ (@Tropic.Mag.weak q4 q12 _ q36 q10 _ (Tropic.spot_intro q4 q12 2 q10 43 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 3 q11 43 rfl rfl) (Classical.byContradiction q45) q43
                                (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q12 _ q36 q11 _ (Tropic.spot_intro q4 q12 3 q11 43 rfl rfl) q6 _ (Tropic.spot_intro q4 q12 0 q6 43 rfl rfl) q61 q62 (@Tropic.Mag.twoMark q4 _))) :);
                                have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q6 43 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 43 rfl rfl) q7 (Tropic.Step.cmp_link _ q36 _ _ q61 q62) _ q64 q65 :);
                                (Tropic.Mag.finish _ _ q66 :)
                              exact Classical.byContradiction q67)
  · intro n m; (set_option backward.isDefEq.respectTransparency false in
                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                let q4 := Tropic.Step.one q3
                let q5 := max (Scale.R.val (f (n + 1)) - (Scale.R.val (f n) + x)) 0
                have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q4 q5) (@Iff.refl _) (step _ m)
                let q8 := Scale.R.val (-f n) + -x - Scale.R.val (-f (n + 1))
                let q9 := max q8 0
                let q10 := Tropic.Op.sub q3 q9 (Tropic.Step.zero q3)
                let q11 : (Tropic.Basis q3) := { base := 35, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => q9) fun h => q10)) (Tropic.fork q3 5
                                                   (Tropic.fork q3 4 (fun h => -Scale.R.val (f n)) fun h => Scale.R.val (f n)) (Tropic.fork q3 6 (fun h => Tropic.Step.zero q3) fun h => -x))) (Tropic.fork q3 11 (Tropic.fork q3 9
                  (Tropic.fork q3 8 (fun h => x) fun h => Scale.R.val (-f n) + -x) (Tropic.fork q3 10 (fun h => -Scale.R.val (f (n + 1))) fun h => Scale.R.val (f (n + 1)))) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => q8) fun h =>
                  Tropic.Op.sub q3 q9 q8) (Tropic.fork q3 14 (fun h => Scale.R.val (f n) + x) (Tropic.fork q3 15 (fun h => Scale.R.val (f (n + 1)) - (Scale.R.val (f n) + x)) fun h => Tropic.Op.sub q3 q5 (Scale.R.val (f
                  (n + 1)) - (Scale.R.val (f n) + x)))))) }
                have q12 := Tropic.spot_intro q3 q11 4 (-Scale.R.val (f n)) 35 rfl rfl
                have q13 := Tropic.spot_intro q3 q11 5 (Scale.R.val (f n)) 35 rfl rfl
                have q14 := Tropic.spot_intro q3 q11 6 (Tropic.Step.zero q3) 35 rfl rfl
                have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.negRow q3 (Scale.R.val (f n)))
                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 7 (-x) 35 rfl rfl) _ _ (Tropic.spot_intro q3 q11 8 x 35 rfl rfl) _ _ q14 (Tropic.Op.negRow q3 x)
                have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
                have q18 := Tropic.spot_intro q3 q11 9 (Scale.R.val (-f n) + -x) 35 rfl rfl
                have q19 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q11 7 (-x) 35 rfl rfl) _ _ q18 rfl
                have q20 := Tropic.spot_intro q3 q11 10 (-Scale.R.val (f (n + 1))) 35 rfl rfl
                have q21 := Tropic.spot_intro q3 q11 11 (Scale.R.val (f (n + 1))) 35 rfl rfl
                have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q14 (Tropic.Op.negRow q3 (Scale.R.val (f (n + 1))))
                have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q8 _ (@Tropic.spot_intro q3 q11 12 q8 35 rfl rfl) _ _ q20 _ _ q18 (@Tropic.Op.subRow q3 _ _)))
                have q24 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
                have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 13 _ 35 rfl rfl) q8 _ (@Tropic.spot_intro q3 q11 12 q8 35 rfl rfl) q9 _ (@Tropic.spot_intro q3 q11 2 q9 35 rfl rfl)
                  (@Tropic.Op.subRow q3 q9 q8)) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 35 rfl rfl) _ _ q14 q9 _ (@Tropic.spot_intro q3 q11 2 q9 35 rfl rfl) (@Tropic.Op.subRow q3 q9 _)))
                have q26 := Tropic.spot_intro q3 q11 14 (Scale.R.val (f n) + x) 35 rfl rfl
                have q27 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q3 q11 8 x 35 rfl rfl) _ _ q26 rfl
                have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 15 _ 35 rfl rfl) _ _ q26 _ _ q21 (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _
                  (@Tropic.spot_intro q3 q11 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 15 _ 35 rfl rfl) q5 _ (@Tropic.spot_intro q3 q11 0 q5 35 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
                have q29 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                have q30 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q29)
                let q33 := Tropic.Step.two q3
                have q34 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 3 q10 35 rfl rfl) _ _ q14 q9 _ (Tropic.spot_intro q3 q11 2 q9 35 rfl rfl)
                  (@Tropic.Op.subRow q3 q9 _)))
                have q49 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q3 q11 16 _ 35 rfl rfl) (@Tropic.Op.maxX q3 _ _)
                have q61 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
                have q63 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (-f n) + -x) (Scale.R.val (-f (n + 1)))) => have q38 := (fun (q37 : ¬Tropic.Cmp q3 (Scale.v g) q4 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :);
                  have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q41 := (fun (q32 : ¬Tropic.Cmp q3 q33 q9 q10) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                  (Tropic.spot_intro q3 q11 3 q10 35 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 35 3)) q35 :);
                  (Tropic.Lin.finish q3 q11 false q9 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q3 q11 2 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 3))))
                  (Tropic.Lin.plus _ _ _ _ _ q34 _ q36) 0 (@Tropic.checked q3 q11 _ 35 rfl rfl) q39 :) :); have q44 := (fun (q31 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q9 q8)) => have q42 := (Tropic.Op.maxComp q3 q8
                  (Tropic.Step.zero q3) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q42 :) :); have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :);
                  have q46 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q3 q11 13 _ 35 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q46 :); have q54 := (fun
                  (q51 : Tropic.Good q3 true true q10) => have q52 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 q8 (Tropic.Step.zero q3)) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q52 :) :);
                  have q56 := (fun (q7 : ¬Tropic.Promo q3 true q10 q5) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 35 rfl rfl) q7 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 35 0))) q48 (Tropic.Pack.spot (Nat.pow 35 16)) q49 :); (Tropic.Lin.finish q3 q11 true q10 true (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q3 _ 3 q10 35 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13))
                  (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 6)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 0 (@Tropic.checked q3 q11 _ 35 rfl rfl) q54 :) :);
                  have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q3 q11 1 q4 35 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q9 35 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rootMark q3 (Scale.v g)) :);
                  have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q3 q11 _ _ (@Tropic.Mag.weak q3 q11 _ q33 q9 _ (Tropic.spot_intro q3 q11 2 q9 35 rfl rfl) q10 _ (Tropic.spot_intro q3 q11 3 q10 35 rfl rfl)
                  (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q11 _ q33 q10 _ (Tropic.spot_intro q3 q11 3 q10 35 rfl rfl) q5 _ (Tropic.spot_intro q3 q11 0 q5 35 rfl rfl) q57 q58
                  (@Tropic.Mag.twoMark q3 _))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 35 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 35 rfl rfl) q6
                  (Tropic.Step.cmp_link _ q33 _ _ q57 q58) _ q60 q61 :); (Tropic.Mag.finish _ _ q62 :)
                exact Classical.byContradiction q63)

theorem slope_sandwich {f : ℕˢ → G.R} (hG : g ≤ G)
    {a b c d x : G.R} (cm : g.Mod c.val) (dm : g.Mod d.val)
    (zero : f 0 = 0)
    (bound : ∀ n : ℕˢ, g.Mod n →
      G.res n * a - c ≤ f n ∧ f n ≤ G.res n * b + d)
    (step : ∀ n : ℕˢ, g.Mod n → (f (n+1)).val =ₐ[g.v] (f n + x).val)
    (lf : Legal f) :
    a.val ≤ₐ[g.v] x.val ∧ x.val ≤ₐ[g.v] b.val := by
  constructor
  · apply slope_lower (lf := by exact fun I => lf I) (f:=f) hG cm
    · intro n m; (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Hy ℝ) := hnatCast n
                  let q3 := q2 * Scale.R.val a
                  let q4 := Scale.R.val (f 0) + q3
                  let q5 := q4 - Scale.R.val c
                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                  let q9 := Tropic.Step.one q8
                  let q13 := q5 - Scale.R.val (f n)
                  let q14 := max q13 0
                  let q15 := Tropic.Step.zero q8
                  let q16 := Tropic.Op.sub q8 q14 q15
                  let q17 := q2 - Scale.R.val (Scale.res G q2)
                  let q18 := Tropic.Step.cost q8 (Scale.v g)
                  let q19 := Scale.res G q2 * a
                  let q20 := Tropic.Op.mul q8 (Scale.R.val a) q2
                  have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q22 := Tropic.Op.sub q8 2 (Scale.v g)
                  let q23 : (Tropic.Basis q8) := { base := 37, env := Tropic.fork q8 12 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q18) (Tropic.fork q8 1 (fun h => q9) fun h => Scale.v g)) (Tropic.fork q8 3 (fun h =>
                                                     q17) (Tropic.fork q8 4 (fun h => q14) fun h => Scale.R.val a))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q17 * Scale.R.val a) (Tropic.fork q8 7 (fun h => q16) fun h => Scale.R.val
                                                     (f 0))) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q3) fun h => q4) (Tropic.fork q8 11 (fun h => q5) fun h => Scale.R.val c)))) (Tropic.fork q8 18 (Tropic.fork q8 15
                    (Tropic.fork q8 13 (fun h => q13) (Tropic.fork q8 14 (fun h => Scale.R.val (f n)) fun h => Tropic.Op.sub q8 q14 q13)) (Tropic.fork q8 16 (fun h => q15) (Tropic.fork q8 17 (fun h => Scale.R.val q19 - Scale.R.val c)
                    fun h => Scale.R.val (Scale.res G q2) * Scale.R.val a))) (Tropic.fork q8 21 (Tropic.fork q8 19 (fun h => Tropic.Op.sub q8 (Scale.R.val q19 - Scale.R.val c) (Scale.R.val (f n))) (Tropic.fork q8 20 (fun h => q20) fun h =>
                    Tropic.Op.mul q8 (Scale.R.val (Scale.res G q2)) (Scale.R.val a))) (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => Tropic.Op.mul q8 q17 (Scale.R.val a)) fun h => 2) (Tropic.fork q8 24 (fun h => q22) fun h => q2)))) }
                  have q24 := Tropic.spot_intro q8 q23 8 (Scale.R.val (f 0)) 37 rfl rfl
                  have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q23 9 q3 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 10 q4 37 rfl rfl) (@Eq.refl (Hy ℝ) q4)
                  have q26 := Tropic.spot_intro q8 q23 12 (Scale.R.val c) 37 rfl rfl
                  have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q23 11 q5 37 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro q8 q23 10 q4 37 rfl rfl) (Tropic.Op.subRow q8 q4 (Scale.R.val c))
                  have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzNeg _ _ _ q27)
                  have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 15 _ 37 rfl rfl) q13 _ (@Tropic.spot_intro q8 q23 13 q13 37 rfl rfl) q14 _ (@Tropic.spot_intro q8 q23 4 q14 37 rfl rfl)
                    (@Tropic.Op.subRow q8 q14 q13)) _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q16 _ (@Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) q15 _ (@Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) q14 _
                    (@Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (@Tropic.Op.subRow q8 q14 q15)))
                  have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q13 _ (@Tropic.spot_intro q8 q23 13 q13 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 14 _ 37 rfl rfl) q5 _
                    (Tropic.spot_intro q8 q23 11 q5 37 rfl rfl) (@Tropic.Op.subRow q8 q5 _))) _ q29
                  have q31 := Tropic.Expand.root q8 q2 (Scale.R.val a) q3 q20 rfl (Tropic.Expand.insComm q8 q2 (Scale.R.val a))
                  have q32 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q8 q23 9 q3 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 20 q20 37 rfl rfl) q31
                  have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 17 _ 37 rfl rfl)
                    (@Tropic.Op.subRow q8 _ _)) _ (Tropic.Lin.rzNeg _ _ _ q32)
                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 17 _ 37 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q8 q23 18 _ 37 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ q33
                  have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q8 q23 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 22 _ 37 rfl rfl) (@Tropic.Expand.root q8 q17 _ _ _ rfl rfl)) _
                    (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 22 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 21 _ 37 rfl rfl) q20 _ (Tropic.spot_intro q8 q23 20 q20 37 rfl rfl) (@Tropic.Expand.sub q8 q2 _ q17 _ q20 _
                    (@Tropic.Op.subRow q8 q2 _) (Tropic.Expand.insComm q8 q2 (Scale.R.val a)) rfl))
                  have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q8 q23 _ _ (@Tropic.spot_intro q8 q23 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 21 _ 37 rfl rfl) (@Tropic.Expand.root q8 _ _ _ _ rfl rfl)) _ q35
                  have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
                  have q38 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q15)
                  have q39 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) q38
                  have q40 := Tropic.Step.of_zero q8 (Scale.R.val (f 0)) true (@Iff.mp _ _ (@RTrop.eq G _ _) zero)
                  have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q24 q40)
                  have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q37) _ q41
                  let q45 := Tropic.Step.two q8
                  have q46 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q16 _ (@Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) q15 _ (Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) q14 _
                    (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (@Tropic.Op.subRow q8 q14 q15)))
                  have q47 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) rfl
                  have q54 := fun (q52 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q52)
                  have q62 := Iff.mp (@RTrop.le G (q19 - c) (f n)) (And.left (bound _ m))
                  have q63 := @Iff.mp (Scale.R.val (q19 - c) ≤ Scale.R.val (f n)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val q19 - Scale.R.val c) (Scale.R.val (f n)))) (@Tropic.Op.leSub q8 _ _) q62
                  have q64 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q8 q23 19 _ 37 rfl rfl) q63
                  have q83 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl)
                  have q84 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q83)
                  have q85 := Tropic.spot_intro q8 q23 2 (Scale.v g) 37 rfl rfl
                  have q89 := fun (q87 : Tropic.Good q8 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q87)
                  have q94 := Tropic.spot_intro q8 q23 5 (Scale.R.val a) 37 rfl rfl
                  have q105 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rscale q8 q23 _ _ (@Tropic.spot_intro q8 q23 23 _ 37 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) 1 2
                    (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q23 q22 _ (@Tropic.spot_intro q8 q23 24 q22 37 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q8 q23 23 _ 37 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
                  have q106 := @Iff.mp _ (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 2 (Scale.v g)) (Scale.two_le g)
                  have q107 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q23 24 q22 37 rfl rfl) q106
                  have q110 := fun (q104 : ¬Tropic.Promo q8 true q9 (Scale.v g)) => have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q104) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 24))) q107 :); (Tropic.Lin.finish q8 q23 true q9 true (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 37 24)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q108) 1 (@Tropic.checked q8 q23 _ 37 rfl rfl)
                                                                    (Tropic.Step.pos_one q8) :)
                  have q111 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110)
                  have q112 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) hG (Tropic.Step.cmp_link _ q45 _ _ q111 q54) (Tropic.Mag.rootMark q8 (Scale.v G))
                  have q155 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 37 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 7)))))))) 37 rfl rfl
                  have q157 := fun (q1 : ¬AlmostLE (Scale.v g) q5 (Scale.R.val (f n))) => have q51 := (fun (q50 : ¬Tropic.Cmp q8 (Scale.v g) q9 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q55 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q51) q54 :); have q57 := (fun (q44 : ¬Tropic.Cmp q8 q45 q14 q16) => have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) q44 :);
                    have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q47 (Tropic.Pack.spot (Nat.pow 37 7)) q48 :); (Tropic.Lin.finish q8 q23 false q14 false (Tropic.Pack.spot (Nat.pow 37 4))
                    (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0 (@Tropic.checked q8 q23 _ 37 rfl rfl) q55 :) :);
                    have q59 := (fun (q43 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q14 q13)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 (Tropic.Op.maxComp q8 q13 q15 q43) :);
                    have q60 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q8 q23 15 _ 37 rfl rfl) q60 :); have q70 := (fun
                    (q67 : Tropic.Good q8 true true q16) => have q68 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q8 q13 q15) q67 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 q68 :) :); have q72 := (fun
                    (q12 : ¬Tropic.Promo q8 true q16 (q17 * Scale.R.val a)) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))
                    (@Tropic.Lin.ofNotPromo q8 q23 q16 _ _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) q12) :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q61 _ q65 :);
                    (Tropic.Lin.finish q8 q23 true q16 true (Tropic.Pack.spot (Nat.pow 37 7)) (@Tropic.spot_intro q8 _ 7 q16 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot
                    (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 37 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 22))
                    (Tropic.Pack.spot (Nat.pow 37 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))))
                    (Tropic.Lin.plus _ _ _ _ _ q42 _ q66) 0 (@Tropic.checked q8 q23 _ 37 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q74 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q57) q55 :); have q76 := (fun (q11 : Tropic.Good q8 false false (Scale.R.val a)) => Tropic.Step.cmp_link _ q45 _ _ q73 q74 (@Tropic.Step.prod_right q8 q17 _ _ rfl q11) :); have q82 := (fun
                    (q80 : Tropic.Good q8 false false q17) => Tropic.Step.cmp_link _ q45 _ _ q73 q74 (@Tropic.Step.prod_left q8 q17 _ _ rfl q80) :); have q134 := (fun (q77 : ¬Tropic.Good q8 false false q3) => have q97 := (fun
                    (q95 : Tropic.Good q8 false false (Scale.R.val a)) => have q96 := (Tropic.Step.prod_right q8 q2 (Scale.R.val a) q3 rfl q95 :); (q77 q96 :) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ q94 _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) (@Scale.R.mod G a) q97 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q99 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q45 q14 _
                    (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) q16 _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) (Classical.byContradiction q57) q55 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q23 _ q45 q16 _
                    (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) q73 q74 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q119 := (fun (q79 : ¬Tropic.Cmp q8 (Scale.v G) q9 q17) =>
                    have q102 := (fun (q86 : Tropic.Cmp q8 q45 q18 q9) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q86 q89 (Tropic.Mag.twoMark q8
                    (Scale.v G)) :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q84 _ q90) (@Tropic.checked q8 q23 _ 37 rfl rfl) :);
                    have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q51) q54 q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ q92 _
                    (@Tropic.Mag.ofUnit q8 q23 _ _ (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 5 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl
                    (@Tropic.Step.cmp_link q8 q45 q16 _ q73 q74))) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q93) _ q99 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q79 q82 _ q100 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :);
                    have q103 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q102) q89 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q113 := (Tropic.Mag.plus _ _ _ _ q84 _
                    (Tropic.Mag.plus _ _ _ _ q103 _ q112) :); have q114 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ q113 (@Tropic.checked q8 q23 _ 37 rfl rfl) :);
                    have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q51) q54 q114 :);
                    have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.ofUnit q8 q23 _ _ (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ q94 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl
                    (@Tropic.Step.cmp_link q8 q45 q16 _ q73 q74))) :); have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q116) _ q99 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q79 q82 _ q117 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :); have q121 := (fun
                    (q78 : Tropic.Cmp q8 (Scale.v G) q2 q9) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q78) (Classical.byContradiction q119) :); have q124 := (fun
                    (q122 : Tropic.Good q8 false false q2) => have q123 := (Tropic.Step.prod_left q8 q2 (Scale.R.val a) q3 rfl q122 :); (q77 q123 :) :); have q128 := (fun (q125 : Tropic.Cmp q8 q45 q18 q9) =>
                    have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) m q124 (@Tropic.Mag.forceMark q8 q23 _ _ _
                    (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q84 _ (@Tropic.Mag.weak q8 q23 _ q45 q18 _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q125 q89
                    (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q23 _ 37 rfl rfl)) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) q121 q54 _ q126 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q127 :) :); have q129 := (Tropic.Mag.weak _ _ _ q45 _ _
                    (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q128) q89 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q130 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q129 _ q112) :);
                    have q131 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ q130 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) m q124 q131 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) q121 q54 _ q132 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :) :); have q136 := (fun (q10 : ¬Tropic.Good q8 false false q2) =>
                    Tropic.Step.prod_nz q8 q2 (Scale.R.val a) q3 rfl q10 q76 (Classical.byContradiction q134) :); have q138 := (fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q2 q9) => Tropic.Step.cmp_z _ _ _ _ q6 (Classical.byContradiction q136) :);
                    have q139 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q138) :); have q140 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q17) (@Iff.refl _) q139 :);
                    have q144 := (Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) (@Scale.R.mod G a) q76 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q145 := (Tropic.Mag.plus _ _ _ _ q144 _
                    (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q45 q14 _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) q16 _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) (Classical.byContradiction q57) q55 (Tropic.Mag.twoMark q8
                    (Scale.v G))) _ (@Tropic.Mag.weak q8 q23 _ q45 q16 _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) q73 q74 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q148 := (fun
                    (q141 : Tropic.Cmp q8 q45 q18 q9) => have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q51) q54
                    (@Tropic.Mag.forceMark q8 q23 _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q84 _ (@Tropic.Mag.weak q8 q23 _ q45 q18 _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) q9 _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q141 q89 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q23 _ 37 rfl rfl)) :); have q143 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.ofUnit q8 q23 _ _
                    (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ q94 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q45 q16 _ q73 q74))) :);
                    have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q143) _ q145 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q140 q82 _ q146 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Mag.weak _ _ _ q45 _ _
                    (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q148) q89 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q150 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q149 _ q112) :);
                    have q151 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ q150 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q51) q54 q151 :); have q153 := (Tropic.Mag.plus _ _ _ _ q152 _ (@Tropic.Mag.ofUnit q8 q23 _ _
                    (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ q94 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q45 q16 _ q73 q74))) :);
                    have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q153) _ q145 :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q140 q82 _ q154 q155 :); (Tropic.Mag.finish _ _ q156 :)
                  exact Classical.byContradiction q157)
    · intro n m; (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  let q4 := Scale.R.val (f (n + 1)) - (Scale.R.val (f n) + Scale.R.val x)
                  let q5 := max q4 0
                  let q6 := Tropic.Op.sub q3 q5 (Tropic.Step.zero q3)
                  let q7 := Tropic.Step.one q3
                  let q8 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) (Tropic.fork q3 1 (fun h => q4) fun h => q5)) (Tropic.fork q3 3 (fun h => q6) (Tropic.fork q3 4
                    (fun h => Tropic.Step.zero q3) fun h => q7)) }
                  have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 11 rfl rfl
                  have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                  have q11 := Tropic.spot_intro q3 q8 4 (Tropic.Step.zero q3) 11 rfl rfl
                  have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q6 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 (Tropic.Step.zero q3))
                  have q13 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q12)
                  have q14 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                  have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q13) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q11 q14)
                  have q17 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q7 q4) (@Iff.refl _) (step _ m)
                  let q19 := Tropic.Step.two q3
                  have q26 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                  have q47 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (f (n + 1))) (Scale.R.val (f n) + Scale.R.val x)) => have q21 := (fun (q20 : ¬Tropic.Cmp q3 (Scale.v g) q7 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                    have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q28 := (fun (q18 : ¬Tropic.Cmp q3 q19 q5 q6) => have q23 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                    (Tropic.spot_intro q3 q8 3 q6 11 rfl rfl) q18 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 11 3)) q23 :);
                    have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q24 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 11 2))
                    (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q25 0 q26 q22 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22 :);
                    have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rootMark q3
                    (Scale.v g)) :); have q34 := (fun (q16 : Tropic.Promo q3 true q6 q4) => have q30 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) q29 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _
                    (@Tropic.Mag.plus q3 q8 _ _ (@Tropic.Mag.weak q3 q8 _ q19 q5 _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) q6 _ (Tropic.spot_intro q3 q8 3 q6 11 rfl rfl) (Classical.byContradiction q28) q22 (@Tropic.Mag.twoMark q3 _)) _
                    (@Tropic.Mag.weak q3 q8 _ q19 q6 _ (Tropic.spot_intro q3 q8 3 q6 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q16) q29 (@Tropic.Mag.twoMark q3 _))) :);
                    have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 5 q7 11 rfl rfl) q17 q30 _ q32 (@Tropic.checked q3 q8 _ 11 rfl rfl) :);
                    (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) q34 :); have q39 := (fun (q36 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) =>
                    have q37 := (Tropic.Op.maxComp q3 q4 (Tropic.Step.zero q3) q36 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22 q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true
                    (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                    (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q40) :); have q45 := (fun (q42 : Tropic.Good q3 true true q6) => have q43 := (Tropic.Step.sign_zero _ q6 (Tropic.Op.maxY q3 q4 (Tropic.Step.zero q3)) q42 :);
                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22 q43 :) :); (Tropic.Lin.finish q3 q8 true q6 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q41) 0 (@Tropic.checked q3 q8 _ 11 rfl rfl) q45 :)
                  exact Classical.byContradiction q47)
  · apply slope_upper (lf := by exact fun I => lf I) (f:=f) hG dm
    · intro n m; (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Hy ℝ) := hnatCast n
                  let q3 := q2 * Scale.R.val b
                  let q4 := Scale.R.val (f 0) + q3
                  let q5 := q4 + Scale.R.val d
                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                  let q9 := Tropic.Step.one q8
                  let q13 := Scale.R.val (f n) - q5
                  let q14 := max q13 0
                  let q15 := Tropic.Step.zero q8
                  let q16 := Tropic.Op.sub q8 q14 q15
                  let q17 := q2 - Scale.R.val (Scale.res G q2)
                  let q18 := Tropic.Step.cost q8 (Scale.v g)
                  let q19 := Scale.res G q2 * b
                  let q20 := Tropic.Op.mul q8 (Scale.R.val b) q2
                  have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q22 := Tropic.Op.sub q8 2 (Scale.v g)
                  let q23 : (Tropic.Basis q8) := { base := 37, env := Tropic.fork q8 12 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q18) (Tropic.fork q8 1 (fun h => q9) fun h => Scale.v g)) (Tropic.fork q8 3 (fun h =>
                                                     q17) (Tropic.fork q8 4 (fun h => q14) fun h => Scale.R.val b))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q17 * Scale.R.val b) (Tropic.fork q8 7 (fun h => q16) fun h => Scale.R.val
                                                     (f 0))) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q3) fun h => q4) (Tropic.fork q8 11 (fun h => Scale.R.val d) fun h => q5)))) (Tropic.fork q8 18 (Tropic.fork q8 15
                    (Tropic.fork q8 13 (fun h => q13) (Tropic.fork q8 14 (fun h => Scale.R.val (f n)) fun h => Tropic.Op.sub q8 q14 q13)) (Tropic.fork q8 16 (fun h => q15) (Tropic.fork q8 17 (fun h => Scale.R.val
                    (Scale.res G q2) * Scale.R.val b) fun h => Scale.R.val q19 + Scale.R.val d))) (Tropic.fork q8 21 (Tropic.fork q8 19 (fun h => Tropic.Op.sub q8 (Scale.R.val (f n)) (Scale.R.val q19 + Scale.R.val d)) (Tropic.fork q8 20
                    (fun h => q20) fun h => Tropic.Op.mul q8 (Scale.R.val (Scale.res G q2)) (Scale.R.val b))) (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => Tropic.Op.mul q8 q17 (Scale.R.val b)) fun h => 2) (Tropic.fork q8 24 (fun h =>
                    q22) fun h => q2)))) }
                  have q24 := Tropic.spot_intro q8 q23 8 (Scale.R.val (f 0)) 37 rfl rfl
                  have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q23 9 q3 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 10 q4 37 rfl rfl) (@Eq.refl (Hy ℝ) q4)
                  have q26 := Tropic.spot_intro q8 q23 11 (Scale.R.val d) 37 rfl rfl
                  have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q23 10 q4 37 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro q8 q23 12 q5 37 rfl rfl) rfl
                  have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ (Tropic.Lin.rzNeg _ _ _ q27)
                  have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 15 _ 37 rfl rfl) q13 _ (@Tropic.spot_intro q8 q23 13 q13 37 rfl rfl) q14 _ (@Tropic.spot_intro q8 q23 4 q14 37 rfl rfl)
                    (@Tropic.Op.subRow q8 q14 q13)) _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q16 _ (@Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) q15 _ (@Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) q14 _
                    (@Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (@Tropic.Op.subRow q8 q14 q15)))
                  have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q13 _ (@Tropic.spot_intro q8 q23 13 q13 37 rfl rfl) q5 _ (Tropic.spot_intro q8 q23 12 q5 37 rfl rfl) _ _
                    (@Tropic.spot_intro q8 q23 14 _ 37 rfl rfl) (@Tropic.Op.subRow q8 _ q5))) _ q29
                  have q31 := Tropic.Expand.root q8 q2 (Scale.R.val b) q3 q20 rfl (Tropic.Expand.insComm q8 q2 (Scale.R.val b))
                  have q32 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q8 q23 9 q3 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 20 q20 37 rfl rfl) q31
                  have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 14 _ 37 rfl rfl)
                    (@Tropic.Op.subRow q8 _ _)) _ q32
                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 17 _ 37 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q8 q23 18 _ 37 rfl rfl) rfl) _ q33
                  have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 22 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 21 _ 37 rfl rfl) q20 _ (Tropic.spot_intro q8 q23 20 q20 37 rfl rfl)
                    (@Tropic.Expand.sub q8 q2 _ q17 _ q20 _ (@Tropic.Op.subRow q8 q2 _) (Tropic.Expand.insComm q8 q2 (Scale.R.val b)) rfl))
                  have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.req q8 q23 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 22 _ 37 rfl rfl)
                    (@Tropic.Expand.root q8 q17 _ _ _ rfl rfl))) _ q35
                  have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.req q8 q23 _ _ (@Tropic.spot_intro q8 q23 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 21 _ 37 rfl rfl)
                    (@Tropic.Expand.root q8 _ _ _ _ rfl rfl))) _ q36
                  have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q34 _ q37)
                  have q39 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q15)
                  have q40 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) q39
                  have q41 := Tropic.Step.of_zero q8 (Scale.R.val (f 0)) false (@Iff.mp _ _ (@RTrop.eq G _ _) zero)
                  have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q40 (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q24 q41)
                  have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q38) _ q42
                  let q46 := Tropic.Step.two q8
                  have q47 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q16 _ (@Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) q15 _ (Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) q14 _
                    (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (@Tropic.Op.subRow q8 q14 q15)))
                  have q48 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q8 q23 16 q15 37 rfl rfl) rfl
                  have q55 := fun (q53 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q53)
                  have q63 := Iff.mp (@RTrop.le G (f n) (q19 + d)) (And.right (bound _ m))
                  have q64 := @Iff.mp (Scale.R.val (f n) ≤ Scale.R.val (q19 + d)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val (f n)) (Scale.R.val q19 + Scale.R.val d))) (@Tropic.Op.leSub q8 _ _) q63
                  have q65 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q8 q23 19 _ 37 rfl rfl) q64
                  have q84 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl)
                  have q85 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q84)
                  have q86 := Tropic.spot_intro q8 q23 2 (Scale.v g) 37 rfl rfl
                  have q90 := fun (q88 : Tropic.Good q8 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q88)
                  have q95 := Tropic.spot_intro q8 q23 5 (Scale.R.val b) 37 rfl rfl
                  have q106 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rscale q8 q23 _ _ (@Tropic.spot_intro q8 q23 23 _ 37 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) 1 2
                    (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q23 q22 _ (@Tropic.spot_intro q8 q23 24 q22 37 rfl rfl) _ _ q86 _ _ (@Tropic.spot_intro q8 q23 23 _ 37 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
                  have q107 := @Iff.mp _ (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 2 (Scale.v g)) (Scale.two_le g)
                  have q108 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q23 24 q22 37 rfl rfl) q107
                  have q111 := fun (q105 : ¬Tropic.Promo q8 true q9 (Scale.v g)) => have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q86 q105) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 24))) q108 :); (Tropic.Lin.finish q8 q23 true q9 true (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 37 24)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q109) 1 (@Tropic.checked q8 q23 _ 37 rfl rfl)
                                                                    (Tropic.Step.pos_one q8) :)
                  have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111)
                  have q113 := Tropic.Mag.weak _ _ _ _ _ _ q86 _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) hG (Tropic.Step.cmp_link _ q46 _ _ q112 q55) (Tropic.Mag.rootMark q8 (Scale.v G))
                  have q156 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 37 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 7)))))))) 37 rfl rfl
                  have q158 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (f n)) q5) => have q52 := (fun (q51 : ¬Tropic.Cmp q8 (Scale.v g) q9 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q56 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q52) q55 :); have q58 := (fun (q45 : ¬Tropic.Cmp q8 q46 q14 q16) => have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) q45 :);
                    have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q48 (Tropic.Pack.spot (Nat.pow 37 7)) q49 :); (Tropic.Lin.finish q8 q23 false q14 false (Tropic.Pack.spot (Nat.pow 37 4))
                    (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 0 (@Tropic.checked q8 q23 _ 37 rfl rfl) q56 :) :);
                    have q60 := (fun (q44 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q14 q13)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 (Tropic.Op.maxComp q8 q13 q15 q44) :);
                    have q61 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q60) :); have q62 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q8 q23 15 _ 37 rfl rfl) q61 :); have q71 := (fun
                    (q68 : Tropic.Good q8 true true q16) => have q69 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q8 q13 q15) q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 q69 :) :); have q73 := (fun
                    (q12 : ¬Tropic.Promo q8 false q16 (q17 * Scale.R.val b)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) q65 (Tropic.Pack.spot (Nat.pow 37 6))
                    (@Tropic.Lin.ofNotPromo q8 q23 q16 _ _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) q12) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q62 _ q66 :);
                    (Tropic.Lin.finish q8 q23 true q16 true (Tropic.Pack.spot (Nat.pow 37 7)) (@Tropic.spot_intro q8 _ 7 q16 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15))
                    (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 37 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22))))) (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.Pack.spot (Nat.pow 37 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot
                    (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.spot (Nat.pow 37 6)))))
                    (Tropic.Lin.plus _ _ _ _ _ q43 _ q67) 0 (@Tropic.checked q8 q23 _ 37 rfl rfl) q71 :) :); have q74 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73) :); have q75 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q58) q56 :); have q77 := (fun (q11 : Tropic.Good q8 false false (Scale.R.val b)) => Tropic.Step.cmp_link _ q46 _ _ q74 q75 (@Tropic.Step.prod_right q8 q17 _ _ rfl q11) :); have q83 := (fun
                    (q81 : Tropic.Good q8 false false q17) => Tropic.Step.cmp_link _ q46 _ _ q74 q75 (@Tropic.Step.prod_left q8 q17 _ _ rfl q81) :); have q135 := (fun (q78 : ¬Tropic.Good q8 false false q3) => have q98 := (fun
                    (q96 : Tropic.Good q8 false false (Scale.R.val b)) => have q97 := (Tropic.Step.prod_right q8 q2 (Scale.R.val b) q3 rfl q96 :); (q78 q97 :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q95 _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) (@Scale.R.mod G b) q98 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q46 q14 _
                    (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) q16 _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) (Classical.byContradiction q58) q56 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.weak q8 q23 _ q46 q16 _
                    (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) q74 q75 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q120 := (fun (q80 : ¬Tropic.Cmp q8 (Scale.v G) q9 q17) =>
                    have q103 := (fun (q87 : Tropic.Cmp q8 q46 q18 q9) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q87 q90 (Tropic.Mag.twoMark q8
                    (Scale.v G)) :); have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q91) (@Tropic.checked q8 q23 _ 37 rfl rfl) :);
                    have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q52) q55 q92 :); have q94 := (Tropic.Mag.plus _ _ _ _ q93 _
                    (@Tropic.Mag.ofUnit q8 q23 _ _ (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 5 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl
                    (@Tropic.Step.cmp_link q8 q46 q16 _ q74 q75))) :); have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q94) _ q100 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q80 q83 _ q101 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :);
                    have q104 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ q86 (Tropic.Step.cost_ub _ _ q103) q90 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q114 := (Tropic.Mag.plus _ _ _ _ q85 _
                    (Tropic.Mag.plus _ _ _ _ q104 _ q113) :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ q114 (@Tropic.checked q8 q23 _ 37 rfl rfl) :);
                    have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q52) q55 q115 :);
                    have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.ofUnit q8 q23 _ _ (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ q95 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl
                    (@Tropic.Step.cmp_link q8 q46 q16 _ q74 q75))) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q117) _ q100 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q80 q83 _ q118 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q122 := (fun
                    (q79 : Tropic.Cmp q8 (Scale.v G) q2 q9) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q79) (Classical.byContradiction q120) :); have q125 := (fun
                    (q123 : Tropic.Good q8 false false q2) => have q124 := (Tropic.Step.prod_left q8 q2 (Scale.R.val b) q3 rfl q123 :); (q78 q124 :) :); have q129 := (fun (q126 : Tropic.Cmp q8 q46 q18 q9) =>
                    have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) m q125 (@Tropic.Mag.forceMark q8 q23 _ _ _
                    (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q85 _ (@Tropic.Mag.weak q8 q23 _ q46 q18 _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q126 q90
                    (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q23 _ 37 rfl rfl)) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) q122 q55 _ q127 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Mag.weak _ _ _ q46 _ _
                    (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ q86 (Tropic.Step.cost_ub _ _ q129) q90 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q131 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q130 _ q113) :);
                    have q132 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ q131 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) m q125 q132 :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 25 q2 37 rfl rfl) q122 q55 _ q133 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :); have q137 := (fun (q10 : ¬Tropic.Good q8 false false q2) =>
                    Tropic.Step.prod_nz q8 q2 (Scale.R.val b) q3 rfl q10 q77 (Classical.byContradiction q135) :); have q139 := (fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q2 q9) => Tropic.Step.cmp_z _ _ _ _ q6 (Classical.byContradiction q137) :);
                    have q140 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q139) :); have q141 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q17) (@Iff.refl _) q140 :);
                    have q145 := (Tropic.Mag.weak _ _ _ _ _ _ q95 _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) (@Scale.R.mod G b) q77 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _
                    (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q46 q14 _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) q16 _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) (Classical.byContradiction q58) q56 (Tropic.Mag.twoMark q8
                    (Scale.v G))) _ (@Tropic.Mag.weak q8 q23 _ q46 q16 _ (Tropic.spot_intro q8 q23 7 q16 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) q74 q75 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q149 := (fun
                    (q142 : Tropic.Cmp q8 q46 q18 q9) => have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q52) q55
                    (@Tropic.Mag.forceMark q8 q23 _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ (@Tropic.Mag.plus q8 q23 _ _ q85 _ (@Tropic.Mag.weak q8 q23 _ q46 q18 _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) q9 _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q142 q90 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q23 _ 37 rfl rfl)) :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.ofUnit q8 q23 _ _
                    (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ q95 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q46 q16 _ q74 q75))) :);
                    have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q144) _ q146 :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q141 q83 _ q147 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :); have q150 := (Tropic.Mag.weak _ _ _ q46 _ _
                    (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ _ q86 (Tropic.Step.cost_ub _ _ q149) q90 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q151 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q150 _ q113) :);
                    have q152 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q18 37 rfl rfl) _ q151 (@Tropic.checked q8 q23 _ 37 rfl rfl) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q14 37 rfl rfl) (Classical.byContradiction q52) q55 q152 :); have q154 := (Tropic.Mag.plus _ _ _ _ q153 _ (@Tropic.Mag.ofUnit q8 q23 _ _
                    (@Tropic.Mag.ofMul q8 q23 q17 _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _ q95 _ _ (@Tropic.spot_intro q8 q23 6 _ 37 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q46 q16 _ q74 q75))) :);
                    have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q154) _ q146 :); have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q17 37 rfl rfl) _ _
                    (Tropic.spot_intro q8 q23 1 q9 37 rfl rfl) q141 q83 _ q155 q156 :); (Tropic.Mag.finish _ _ q157 :)
                  exact Classical.byContradiction q158)
    · intro n m; (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Scale.R.val (f n) + Scale.R.val x
                  let q3 := Scale.R.val (f (n + 1))
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  let q6 := q2 - q3
                  let q7 := max q6 0
                  let q8 := Tropic.Step.zero q5
                  let q9 := Tropic.Op.sub q5 q7 q8
                  let q10 := q3 - Scale.R.val (f n + x)
                  let q11 := Tropic.Step.one q5
                  let q12 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 q7 q6)) (Tropic.fork q5 5
                    (Tropic.fork q5 4 (fun h => q7) fun h => q9) (Tropic.fork q5 6 (fun h => q8) (Tropic.fork q5 7 (fun h => q10) fun h => q11))) }
                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q3 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q2 17 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
                  have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q12 3 _ 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q7 17 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
                  have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                  have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q9 _ (@Tropic.spot_intro q5 q12 5 q9 17 rfl rfl) q8 _ (@Tropic.spot_intro q5 q12 6 q8 17 rfl rfl) q7 _
                    (Tropic.spot_intro q5 q12 4 q7 17 rfl rfl) (@Tropic.Op.subRow q5 q7 q8))) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q10 _ (@Tropic.spot_intro q5 q12 7 q10 17 rfl rfl) q2 _
                    (Tropic.spot_intro q5 q12 2 q2 17 rfl rfl) q3 _ (Tropic.spot_intro q5 q12 1 q3 17 rfl rfl) (@Tropic.Op.subRow q5 q3 q2)))
                  have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                  have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
                  have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q12 6 q8 17 rfl rfl) q18
                  have q20 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot (Nat.pow 17 6)) q19
                  let q23 := Tropic.Step.two q5
                  have q24 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q9 _ (@Tropic.spot_intro q5 q12 5 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q5 q12 6 q8 17 rfl rfl) q7 _
                    (Tropic.spot_intro q5 q12 4 q7 17 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
                  have q25 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q12 6 q8 17 rfl rfl) rfl
                  have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q11 q10) (@Iff.refl _) (step _ m)
                  have q52 := fun (q1 : ¬AlmostLE (Scale.v g) q2 q3) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.v g) q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q33 := (fun (q22 : ¬Tropic.Cmp q5 q23 q7 q9) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                    (Tropic.spot_intro q5 q12 5 q9 17 rfl rfl) q22 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 6)) q25 (Tropic.Pack.spot (Nat.pow 17 5)) q26 :); (Tropic.Lin.finish q5 q12 false q7 false
                    (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q5 q12 4 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0
                    (@Tropic.checked q5 q12 _ 17 rfl rfl) q31 :) :); have q35 := (fun (q21 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31
                    (Tropic.Op.maxComp q5 q6 q8 q21) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q12 3 _ 17 rfl rfl) q36 :);
                    have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 8 q11 17 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q7 17 rfl rfl)
                    (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q44 := (fun (q38 : Tropic.Promo q5 false q9 q10) => have q40 := (Tropic.Step.cmp_link _ q23 _ _
                    (Tropic.Step.promo_cmp _ _ _ _ q38) q39 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q23 q7 _ (Tropic.spot_intro q5 q12 4 q7 17 rfl rfl) q9 _
                    (Tropic.spot_intro q5 q12 5 q9 17 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q23 q9 _ (Tropic.spot_intro q5 q12 5 q9 17 rfl rfl) q10 _
                    (Tropic.spot_intro q5 q12 7 q10 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q38) q39 (@Tropic.Mag.twoMark q5 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 7 q10 17 rfl rfl) _ _
                    (Tropic.spot_intro q5 q12 8 q11 17 rfl rfl) q30 q40 _ q42 (@Tropic.checked q5 q12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                    (Tropic.spot_intro q5 q12 7 q10 17 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q37 (Tropic.Pack.spot (Nat.pow 17 7)) q45 :); have q50 := (fun
                    (q47 : Tropic.Good q5 true true q9) => have q48 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q48 :) :);
                    (Tropic.Lin.finish q5 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                       (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                       (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 7))))
                       (Tropic.Lin.plus _ _ _ _ _ q20 _ q46) 0 (@Tropic.checked q5 q12 _ 17 rfl rfl) q50 :)
                  exact Classical.byContradiction q52)

end OAI.NumberTheory.RankCircuits.NSA
