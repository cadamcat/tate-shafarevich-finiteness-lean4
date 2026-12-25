-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Flags.Planes
public import OAI.NumberTheory.RankCircuits.Rich.Club
public import OAI.NumberTheory.RankCircuits.Rich.Supply
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
variable {g : Scale} {A : Arena g}

namespace Pt

theorem bounded_large {I : NSA.Obj} {v : I → A.Obj} {x : ∀ i, (v i).Pt}
    (lv : Legal v) (lx : Legal x) : ∃ b, 0 ≤ b ∧ ∀ i, (x i).box b := by
  by_contra! h
  have m (n : ℕ) : g.Mod (g.v ^ n) := g.mod_iff.mpr ⟨n, by rw [abs_of_nonneg (pow_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                              let q4 := Tropic.Step.one q3
                                                                                              have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                              have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                Tropic.Op.sub q3 2 (Scale.v g)) fun h => Scale.v g) }) 0 2 11 rfl rfl
                                                                                              have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                Tropic.Op.sub q3 2 (Scale.v g)) fun h => Scale.v g) }) 1 q4 11 rfl rfl
                                                                                              have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                                                              have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6
                                                                                                (Tropic.Op.subRow q3 2 (Scale.v g))
                                                                                              have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                              have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                Tropic.Op.sub q3 2 (Scale.v g)) fun h => Scale.v g) }) 3 (Scale.v g) 11 rfl rfl
                                                                                              have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                Tropic.Op.sub q3 2 (Scale.v g)) fun h => Scale.v g) }) 2 (Tropic.Op.sub q3 2 (Scale.v g)) 11 rfl rfl
                                                                                              have q14 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v g))) (Tropic.Op.leSub q3 2 (Scale.v g)) (Scale.two_le g)
                                                                                              have q17 := fun (q1 : ¬0 ≤ Scale.v g) => have q12 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q11 (Tropic.Step.sign_cover q3 (Scale.v g) q1) :);
                                                                                                have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q12 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14) :);
                                                                                                (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                   Tropic.Op.sub q3 2 (Scale.v g)) fun h => Scale.v g) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl)
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                   (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q15) 1
                                                                                                   (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                              exact Classical.byContradiction q17)) n)]⟩
  have (n : ℕ) : ∃ i, ¬(x i).box (g.res (g.v ^ n)) := h _ (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := Scale.res g (Scale.v g ^ n)
                                                               have q3 := Tropic.Op.impApp _ _ (@Scale.res_approx g (Scale.v g ^ n :)) (m n)
                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                               let q6 := Tropic.Step.one q5
                                                               let q7 := Scale.R.val q2
                                                               let q8 := Scale.v g ^ n - q7
                                                               have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q6 q8) (@Iff.refl _) q3
                                                               have q11 := @instZeroLEOneClassHy _ _ _ _ Real.instZeroLEOneClass
                                                               have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               have q13 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q12)
                                                               let q15 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                               let q16 := Tropic.Step.one q15
                                                               have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               have q18 := Tropic.spot_intro q15 ({ base := 11, env := Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => 2) fun h => q16) (Tropic.fork q15 2 (fun h => Tropic.Op.sub q15 2
                                                                 (Scale.v g)) fun h => Scale.v g) }) 0 2 11 rfl rfl
                                                               have q19 := Tropic.spot_intro q15 ({ base := 11, env := Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => 2) fun h => q16) (Tropic.fork q15 2 (fun h => Tropic.Op.sub q15 2
                                                                 (Scale.v g)) fun h => Scale.v g) }) 1 q16 11 rfl rfl
                                                               have q20 := Tropic.Lin.rscale _ _ _ _ q18 _ _ q19 _ _ (Tropic.Op.castRow q15 2)
                                                               have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q15 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 3 _ 11 rfl rfl) _ _ q18 (Tropic.Op.subRow q15 2 (Scale.v g))
                                                               have q22 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                                               have q23 := Tropic.spot_intro q15 ({ base := 11, env := Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => 2) fun h => q16) (Tropic.fork q15 2 (fun h => Tropic.Op.sub q15 2
                                                                 (Scale.v g)) fun h => Scale.v g) }) 3 (Scale.v g) 11 rfl rfl
                                                               have q25 := Tropic.spot_intro q15 ({ base := 11, env := Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => 2) fun h => q16) (Tropic.fork q15 2 (fun h => Tropic.Op.sub q15 2
                                                                 (Scale.v g)) fun h => Scale.v g) }) 2 (Tropic.Op.sub q15 2 (Scale.v g)) 11 rfl rfl
                                                               have q26 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 2 (Scale.v g))) (Tropic.Op.leSub q15 2 (Scale.v g)) (Scale.two_le g)
                                                               have q29 := fun (q14 : ¬0 ≤ Scale.v g) => have q24 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q23 (Tropic.Step.sign_cover q15 (Scale.v g) q14) :);
                                                                 have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                 (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q25 q26) :); (Tropic.Lin.finish q15 ({ base := 11, env := Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => 2) fun h => q16) (Tropic.fork q15 2
                                                                                                                    (fun h => Tropic.Op.sub q15 2 (Scale.v g)) fun h => Scale.v g) }) true q16 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                    (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q27) 1
                                                                                                                    (@Tropic.checked q15 _ _ 11 rfl rfl) (Tropic.Step.pos_one q15) :)
                                                               have q30 := @pow_nonneg _ _ _ _ q11 q13 (Classical.byContradiction q29) n
                                                               let q31 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val g 0) q7
                                                               let q32 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h => q31)) (Tropic.fork q5 3 (fun h =>
                                                                 q7) (Tropic.fork q5 4 (fun h => Scale.v g ^ n) fun h => Tropic.Step.zero q5)) }
                                                               have q33 := Tropic.spot_intro q5 q32 4 (Scale.v g ^ n :) 9 rfl rfl
                                                               let q45 := Tropic.Step.two q5
                                                               have q57 := Tropic.Lin.ofZero _ _ false q31 _ (@Tropic.Lin.rzNeg q5 q32 _ (@Tropic.Lin.radd q5 q32 q31 _ (Tropic.spot_intro q5 q32 2 q31 9 rfl rfl) q7 _
                                                                 (Tropic.spot_intro q5 q32 3 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q32 5 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q7)))
                                                               have q58 := Tropic.spot_intro q5 q32 5 (Tropic.Step.zero q5) 9 rfl rfl
                                                               have q66 := Tropic.checked q5 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                                               have q68 := fun (q1 : ¬0 ≤ q2) => have q38 := (fun (q37 : Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le g _ q2) q37) :); have q40 := (fun
                                                                 (q10 : ¬Tropic.Promo q5 true q7 q8) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q32 0 q8 9 rfl rfl) q10 :); have q35 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Lin.ofGood _ _ true q7 false _ _ q33 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q34 :);
                                                                 have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q7 _ (@Tropic.Lin.radd q5 _ q8 _ (@Tropic.spot_intro q5 _ 0 q8 9 rfl rfl) q7 _
                                                                 (@Tropic.spot_intro q5 _ 3 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q7))) _ q35 :); (Tropic.Lin.finish q5 q32 true q7 false
                                                                 (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q5 _ 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                                 (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 9 0))))) q36 0 (@Tropic.checked q5 q32 _ 9 rfl rfl) q38 :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :); have q44 := (fun
                                                                 (q42 : Tropic.Good q5 false false q7) => have q43 := (@Iff.mpr _ (Tropic.Good q5 true false q7) (@RTrop.le g 0 q2) (Tropic.Step.of_zero q5 q7 false q42) :); (q1 q43 :) :);
                                                                 have q50 := (fun (q47 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val g 0) q7) => have q48 := (Tropic.Step.of_zero q5 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q7) q47) :);
                                                                 have q49 := (@Iff.mpr _ (Tropic.Good q5 true false q7) (@RTrop.le g 0 q2) q48 :); (q1 q49 :) :); have q51 := (Tropic.Op.impApp _ _ (@Scale.R.gap g 0 q2) (Iff.mpr
                                                                 (@Iff.refl _) q50) :); have q53 := (fun (q46 : ¬Tropic.Cmp q5 (Scale.v g) q6 q31) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 q31) (@Iff.refl _) q51 (@Iff.mpr _ _
                                                                 (@Iff.refl _) q46) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q32 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q32 2 q31 9 rfl rfl)
                                                                 (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q55 := (Tropic.Mag.weak _ _ _ q45 _ _
                                                                 (Tropic.spot_intro q5 q32 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q32 0 q8 9 rfl rfl) q41 q44 (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                                                 have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q63 := (fun (q56 : ¬Tropic.Cmp q5 q45 q31 q7) =>
                                                                 have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q32 3 q7 9 rfl rfl) q56 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q31 true _ _ q58 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q59 :); (Tropic.Lin.finish q5 q32 false q31 true
                                                                 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q32 2 q31 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                                                 (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q5 q32 _ 9 rfl rfl) q61 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q5 q32 2 q31 9 rfl rfl) _ _ (Tropic.spot_intro q5 q32 3 q7 9 rfl rfl) (Classical.byContradiction q63) q61 (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                                                                 have q65 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q64) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q32 0 q8 9 rfl rfl) _ _
                                                                 (Tropic.spot_intro q5 q32 1 q6 9 rfl rfl) q9 (Tropic.Step.cmp_link _ q45 _ _ q41 q44) _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
                                                               exact Classical.byContradiction q68))
  choose s hs using this
  obtain ⟨f,e⟩ := extend_seq s
  obtain ⟨b,_,hb⟩ := bounded (x := fun j : HFin horizonN => x (f (hval j))) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (lv J) (Plot.app (legal_ieval_const f J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
    (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›))))
    (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (lx J) (Plot.app (legal_ieval_const f J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x_1›))))
  obtain ⟨n,k⟩ := g.mod_iff.mp (show g.Mod b.val by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := fun (q1 : ¬Scale.Mod g (Scale.R.val b)) => q1 (@Scale.R.mod g b)
                                                     exact Classical.byContradiction q2))
  -- As in Saturation.idx_std.
  obtain ⟨j,hj⟩ : ∃ j : HFin horizonN, hval j = std n := by
    have p := horizonN_gt n
    (suffices q0 : ∀ (capture : ℕ), n < capture → ∃ (j : Fin capture), j.val = n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ n) :); have q22 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
          have q21 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), n < q2 (q7.run i)) => have q17 := (fun (q9 : Obj.El (HFin horizonN)) (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q10.run i))))
          (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ q9 _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN q9) _ q14 :); (Transfer.tr_eq _ _ (hval q9) _ _ _ q15
          (@Transfer.tr_std q10.stage ℕ n) :) :); have q18 := (Transfer.tr_ex (HFin horizonN) _ (fun j => hval j = std n) (fun i j => j.val = n) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 _ (q8 q19)) :); (Transfer.doneBase q7.stage _ q20 :) :);
          (Transfer.dischargeProof _ _ _ p _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
        exact Transfer.doneClose _ _ q24); clear p; intro capture p); exact ⟨⟨n,p⟩,rfl⟩
  have z := hb j
  rw [hj,e] at z
  exact hs n (z.mono (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := Scale.res g (Scale.v g ^ n)
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Scale.R.val q2
                          let q6 := Tropic.Op.sub q4 (Scale.R.val b) q5
                          let q7 := Scale.v g ^ n - q5
                          let q8 := Tropic.Step.one q4
                          have q9 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h => Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n))
                            (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) 0 q6 17 rfl rfl
                          have q10 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                 Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h => Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n))
                            (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) 1 q5 17 rfl rfl
                          have q11 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                 Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h => Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n))
                            (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) 2 (Scale.R.val b) 17 rfl rfl
                          have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 (Scale.R.val b) q5)
                          have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 17 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q4 _ 4 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                          have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                          have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) _ _
                            (@Tropic.spot_intro q4 _ 4 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 _ q7 _ (@Tropic.spot_intro q4 _ 7 q7 17 rfl rfl) q5 _ q10 _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl)
                            (@Tropic.Op.subRow q4 _ q5)))
                          have q16 := Tropic.Op.maxX q4 (Scale.R.val b) (Tropic.Op.neg q4 (Scale.R.val b))
                          have q17 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                 Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h => Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n))
                            (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) 3 (Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b)) 17 rfl rfl
                          have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Lin.ofGood _ _ true q6 false _ _ q17 q16)
                          have q20 := Tropic.Op.impApp _ _ (@Scale.res_approx g (Scale.v g ^ n :)) (m n)
                          have q21 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q8 q7) (@Iff.refl _) q20
                          have q38 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                 Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h => Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n))
                            (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) 7 q7 17 rfl rfl
                          have q39 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                 Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h => Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n))
                            (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) 5 (Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n) :) 17 rfl rfl
                          have q40 := Tropic.Op.leSub q4 (|Scale.R.val b|) (Scale.v g ^ n :)
                          have q41 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n)) :) q40 k
                          have q47 := fun (q1 : ¬b ≤ q2) => have q24 := (fun (q22 : Tropic.Good q4 false false q6) => have q23 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (Scale.R.val b) q5)
                            (Tropic.Step.of_zero _ _ true q22) :); (q1 (Iff.mpr (@RTrop.le g b q2) q23) :) :); have q30 := (fun (q27 : Scale.R.val b = q5) => have q28 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                            (@Tropic.Op.eqSub q4 _ q5) q27) :); have q29 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (Scale.R.val b) q5) q28 :); (q1 (Iff.mpr (@RTrop.le g b q2) q29) :) :);
                            have q31 := (Tropic.Op.impApp _ _ (@Scale.R.gap g b q2) (Iff.mpr (@Iff.refl _) q30) :); have q33 := (fun (q26 : ¬Tropic.Cmp q4 (Scale.v g) q8 q6) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 (Scale.R.val b - q5))
                            (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q8 17 rfl rfl) _ _ q9 (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q21)
                            (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q37 := (fun (q19 : Tropic.Promo q4 true q6 q7) => have q25 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q24 :);
                            have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.weak q4 _ _ _ q6 _ q9 q7 _ (@Tropic.spot_intro q4 _ 7 q7 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q24 (@Tropic.Mag.twoMark q4 _)) :);
                            have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 q8 17 rfl rfl) q21 q25 _ q35 (@Tropic.checked q4 _ _ 17 rfl rfl) :);
                            (Tropic.Mag.finish _ _ q36 :) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q39 q41) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 17 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q37) :); have q45 := (fun (q43 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@RTrop.le g b q2) (@Iff.mpr _ _ (Tropic.Op.leSub q4
                            (Scale.R.val b) q5) q43)) :); (Tropic.Lin.finish q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h =>
                                                                                      Tropic.Op.sub q4 |Scale.R.val b| (Scale.R.val b))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |Scale.R.val b|) fun h =>
                                                             Tropic.Op.sub q4 |Scale.R.val b| (Scale.v g ^ n)) (Tropic.fork q4 6 (fun h => Scale.v g ^ n) (Tropic.fork q4 7 (fun h => q7) fun h => q8))) } : (Tropic.Basis q4)) :) true q6 true
                                                             (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.spot (Nat.pow 17 3)))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q42) 0
                                                             (@Tropic.checked q4 _ _ 17 rfl rfl) q45 :)
                          exact Classical.byContradiction q47)))

variable {I : NSA.Obj.{3}} {v : I → A.Obj}
    {x y : ∀ i, (v i).Pt} {t : I → g.R}

theorem petit_ambient (hx : Richly x) : Petit v := A.petit_ambient hx

theorem rich_shift (hx : Richly x) (ht : Petit t) :
    Richly (fun i => (x i).shift (t i)) := by
  have := petit_ambient hx
  unfold shift; (set_option backward.isDefEq.respectTransparency false in
                 have q11 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : v q1 ≍ v q2) (q4 : t q1 ≍ t q2) => have q9 := (fun (q5 : Scale.R g) (q6 : Scale.R g) (q7 : q5 = q6) => @Eq.ndrec (Scale.R g) q5 (fun a' => Obj.const
                   (v q1) q5 ≍ Obj.const (v q1) a') (@HEq.refl (A.Pt (v q1)) (Obj.const (v q1) q5)) q6 q7 :);
                   (@Eq.ndrec A.Obj (v q1) (fun V' => ∀ (a a' : Scale.R g), a = a' → Obj.const (v q1) a ≍ Obj.const V' a') q9 (v q2) (eq_of_heq q3) (t q1) (t q2) (eq_of_heq q4) :)
                 have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted this)
                 have q21 := fun (q13 : Probe) => have q19 := (fun (q14 : Probe) (q15 : Obj.El (Arr q14.obj q13.obj)) (q16 : Obj.El q14.obj → Obj.El I) (q17 : Plot q16) => have q18 := (Plot.app (@Obj.legal_const g A q14) (Plot.app
                   (Petit.legal this q14) q17) :); (Plot.app q18 (Plot.app (Petit.legal ht q14) q17) :) :);
                   (@plot_fun q13 (fun i => Obj.El I) (fun i x => A.Pt (v x)) (internalSpace Dyn) A.ptSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => A.lawPt (v x)) (fun i i_1 => Obj.const (v i_1) (t i_1)) q19 :)
                 have q22 := Petit.of_knotted (RichMeta.Knot.plug q12 (Petit.knotted ht)) q21
                 exact rich_add _ hx (rich_petit _ this q22))

theorem rich_clip (hx : Richly x) (ht : Petit t) :
    Richly (fun i => (x i).clip (t i)) := by
  have := petit_ambient hx
  unfold clip; (set_option backward.isDefEq.respectTransparency false in
                have q11 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : v q1 ≍ v q2) (q4 : -t q1 ≍ -t q2) => have q9 := (fun (q5 : Scale.R g) (q6 : Scale.R g) (q7 : q5 = q6) => @Eq.ndrec (Scale.R g) q5 (fun a' => Obj.const
                  (v q1) q5 ≍ Obj.const (v q1) a') (@HEq.refl (A.Pt (v q1)) (Obj.const (v q1) q5)) q6 q7 :);
                  (@Eq.ndrec A.Obj (v q1) (fun V' => ∀ (a a' : Scale.R g), a = a' → Obj.const (v q1) a ≍ Obj.const V' a') q9 (v q2) (eq_of_heq q3) (-t q1) (-t q2) (eq_of_heq q4) :)
                have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted this)
                have q17 := fun (q13 : Obj.El I) (q14 : Obj.El I) (q15 : t q13 ≍ t q14) => @Eq.ndrec _ (t q13) (fun a' => -t q13 ≍ -a') (@HEq.refl (Scale.R g) (-t q13)) (t q14) (eq_of_heq q15)
                have q18 := RichMeta.Knot.plug (OnKernel.all q17) (Petit.knotted ht)
                have q28 := fun (q19 : Probe) => have q26 := (fun (q20 : Probe) (q21 : Obj.El (Arr q20.obj q19.obj)) (q22 : Obj.El q20.obj → Obj.El I) (q23 : Plot q22) => have q24 := (Plot.app (@Obj.legal_const g A q20) (Plot.app
                  (Petit.legal this q20) q23) :); have q25 := (Plot.app (@Scale.legal_neg g q20) (Plot.app (Petit.legal ht q20) q23) :); (Plot.app q24 q25 :) :);
                  (@plot_fun q19 (fun i => Obj.El I) (fun i x => A.Pt (v x)) (internalSpace Dyn) A.ptSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => A.lawPt (v x)) (fun i i_1 => Obj.const (v i_1) (-t i_1)) q26 :)
                have q29 := Petit.of_knotted (RichMeta.Knot.plug q12 q18) q28
                have q40 := fun (q30 : Obj.El I) (q31 : Obj.El I) (q32 : v q30 ≍ v q31) (q33 : t q30 ≍ t q31) => have q38 := (fun (q34 : Scale.R g) (q35 : Scale.R g) (q36 : q34 = q35) => @Eq.ndrec (Scale.R g) q34 (fun a' => Obj.const
                  (v q30) q34 ≍ Obj.const (v q30) a') (@HEq.refl (A.Pt (v q30)) (Obj.const (v q30) q34)) q35 q36 :);
                  (@Eq.ndrec A.Obj (v q30) (fun V' => ∀ (a a' : Scale.R g), a = a' → Obj.const (v q30) a ≍ Obj.const V' a') q38 (v q31) (eq_of_heq q32) (t q30) (t q31) (eq_of_heq q33) :)
                have q41 := RichMeta.Knot.plug (OnKernel.all q40) (Petit.knotted this)
                have q50 := fun (q42 : Probe) => have q48 := (fun (q43 : Probe) (q44 : Obj.El (Arr q43.obj q42.obj)) (q45 : Obj.El q43.obj → Obj.El I) (q46 : Plot q45) => have q47 := (Plot.app (@Obj.legal_const g A q43) (Plot.app
                  (Petit.legal this q43) q46) :); (Plot.app q47 (Plot.app (Petit.legal ht q43) q46) :) :);
                  (@plot_fun q42 (fun i => Obj.El I) (fun i x => A.Pt (v x)) (internalSpace Dyn) A.ptSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => A.lawPt (v x)) (fun i i_1 => Obj.const (v i_1) (t i_1)) q48 :)
                have q51 := Petit.of_knotted (RichMeta.Knot.plug q41 (Petit.knotted ht)) q50
                exact rich_inf _ (rich_sup _ hx (rich_petit _ this q29)) (rich_petit _ this q51))

theorem rich_seg (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    Richly (fun i => (x i).seg (y i) (t i)) := by unfold seg; (set_option backward.isDefEq.respectTransparency false in
                                                               have q5 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : min (max (t q1) 0) 1 ≍ min (max (t q2) 0) 1) => @Eq.ndrec _ (min (max (t q1) 0) 1) (fun a' => 1 - min (max
                                                                 (t q1) 0) 1 ≍ 1 - a') (@HEq.refl _ _) (min (max (t q2) 0) 1) (eq_of_heq q3)
                                                               have q15 := fun (q6 : Obj.El I) (q7 : Obj.El I) (q8 : max (t q6) 0 ≍ max (t q7) 0) => have q13 := (fun (q9 : Scale.R g) (q10 : Scale.R g) (q11 : q9 = q10) => @Eq.ndrec _ q9
                                                                 (fun a' => min (max (t q6) 0) q9 ≍ min (max (t q6) 0) a') (@HEq.refl (Scale.R g) (min (max (t q6) 0) q9)) q10 q11 :);
                                                                 (@Eq.ndrec (Scale.R g) (max (t q6) 0) (fun a' => ∀ (a a'_1 : Scale.R g), a = a'_1 → min (max (t q6) 0) a ≍ min a' a'_1) q13 (max (t q7) 0) (eq_of_heq q8) 1 1 (eq_of_heq
                                                                 (@HEq.refl (Scale.R g) 1)) :)
                                                               have q25 := fun (q16 : Obj.El I) (q17 : Obj.El I) (q18 : t q16 ≍ t q17) => have q23 := (fun (q19 : Scale.R g) (q20 : Scale.R g) (q21 : q19 = q20) => @Eq.ndrec _ q19 (fun a' =>
                                                                 max (t q16) q19 ≍ max (t q16) a') (@HEq.refl (Scale.R g) (max (t q16) q19)) q20 q21 :);
                                                                 (@Eq.ndrec (Scale.R g) (t q16) (fun a' => ∀ (a a'_1 : Scale.R g), a = a'_1 → max (t q16) a ≍ max a' a'_1) q23 (t q17) (eq_of_heq q18) 0 0 (eq_of_heq (@HEq.refl
                                                                 (Scale.R g) 0)) :)
                                                               have q26 := RichMeta.Knot.plug (OnKernel.all q25) (Petit.knotted ht)
                                                               have q27 := RichMeta.Knot.plug (OnKernel.all q5) (RichMeta.Knot.plug (OnKernel.all q15) q26)
                                                               have q39 := fun (q28 : Probe) => have q37 := (fun (q29 : Probe) (q30 : Obj.El (Arr q29.obj q28.obj)) (q31 : Obj.El q29.obj → Obj.El I) (q32 : Plot q31) => have q33 := (Plot.app
                                                                 (@Scale.legal_sub g q29) (@legal_auto _ _ _ (Scale.instAllLegalR g) 1 q29) :); have q34 := (Plot.app (@Scale.legal_max g q29) (Plot.app (Petit.legal ht q29) q32) :);
                                                                 have q35 := (Plot.app q34 (@legal_auto _ _ _ (Scale.instAllLegalR g) 0 q29) :); have q36 := (Plot.app (Plot.app (@Scale.legal_min g q29) q35) (@legal_auto _ _ _
                                                                 (Scale.instAllLegalR g) 1 q29) :); (Plot.app q33 q36 :) :); (@plot_fun q28 (fun i => Obj.El I) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn))
                                                                                                                                (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 =>
                                                                                                                                1 - min (max (t i_1) 0) 1) q37 :)
                                                               have q50 := fun (q40 : Probe) => have q48 := (fun (q41 : Probe) (q42 : Obj.El (Arr q41.obj q40.obj)) (q43 : Obj.El q41.obj → Obj.El I) (q44 : Plot q43) => have q45 := (Plot.app
                                                                 (@Scale.legal_max g q41) (Plot.app (Petit.legal ht q41) q44) :); have q46 := (Plot.app q45 (@legal_auto _ _ _ (Scale.instAllLegalR g) 0 q41) :); (Plot.app (Plot.app
                                                                 (@Scale.legal_min g q41) q46) (@legal_auto _ _ _ (Scale.instAllLegalR g) 1 q41) :) :);
                                                                 (@plot_fun q40 (fun i => Obj.El I) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                    Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => min (max (t i_1) 0) 1) q48 :)
                                                               have q51 := Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q15) q26) q50
                                                               exact rich_add _ (rich_smul _ (Petit.of_knotted q27 q39) hx) (rich_smul _ q51 hy))

theorem twoway_pair (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).pair (y i)) :=
  A.twoway_pairing hx hy

theorem twoway_tr (hx : Richly x) :
    TwoWay (fun i => (x i).tr) := by
  have := petit_ambient hx
  unfold tr; (set_option backward.isDefEq.respectTransparency false in
              have q10 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : v q1 ≍ v q2) => have q8 := (fun (q4 : Scale.R g) (q5 : Scale.R g) (q6 : q4 = q5) => @Eq.ndrec (Scale.R g) q4 (fun a' => Obj.const (v q1) q4 ≍ Obj.const (v q1) a')
                (@HEq.refl (A.Pt (v q1)) (Obj.const (v q1) q4)) q5 q6 :); (@Eq.ndrec A.Obj (v q1) (fun V' => ∀ (a a' : Scale.R g), a = a' → Obj.const (v q1) a ≍ Obj.const V' a') q8 (v q2) (eq_of_heq q3) 1 1 (eq_of_heq (@HEq.refl
                (Scale.R g) 1)) :)
              have q11 := RichMeta.Knot.plug (OnKernel.all q10) (Petit.knotted this)
              have q21 := fun (q12 : Probe) => have q19 := (fun (q13 : Probe) (q14 : Obj.El (Arr q13.obj q12.obj)) (q15 : Obj.El q13.obj → Obj.El I) (q16 : Plot q15) => have q17 := (Plot.app (@Obj.legal_const g A q13) (Plot.app
                (Petit.legal this q13) q16) :); (Plot.app q17 (@legal_auto _ _ _ (Scale.instAllLegalR g) 1 q13) :) :);
                (@plot_fun q12 (fun i => Obj.El I) (fun i x => A.Pt (v x)) (internalSpace Dyn) A.ptSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => A.lawPt (v x)) (fun i i_1 => Obj.const (v i_1) 1) q19 :)
              exact twoway_pair hx (rich_petit _ this (Petit.of_knotted q11 q21)))

theorem twoway_owe (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    TwoWay (fun i => (x i).owe (y i) (t i)) := by unfold owe; (set_option backward.isDefEq.respectTransparency false in
                                                               exact TwoWay.sub (twoway_tr (rich_sup _ (rich_shift hx ht) hy)) (twoway_tr hy))

theorem twoway_d₁ (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).d₁ (y i)) := by unfold d₁; (set_option backward.isDefEq.respectTransparency false in
                                                       have q8 := fun (q1 : Probe) => have q6 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El I) (q5 : Plot q4) => @legal_auto _ _ _
                                                         (Scale.instAllLegalR g) 0 q2 :); (@plot_fun q1 (fun i => Obj.El I) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                             instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => 0) q6 :)
                                                       have q9 := Petit.of_knotted (@Knotted.const I (Scale.R g) 0) q8
                                                       exact TwoWay.add (twoway_owe hx hy q9) (twoway_owe hy hx q9))

theorem twoway_d_sq (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).d (y i)^2) := by
  simp only [d_sq_pair]; (set_option backward.isDefEq.respectTransparency false in
                          have q1 := TwoWay.add (twoway_pair hx hx) (twoway_pair hy hy)
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q3 := RichRules.mul_twoway_left (@Global.const g I 2) (twoway_pair hx hy)
                          exact TwoWay.sub q1 q3)

theorem twoway_norm_sq (hx : Richly x) :
    TwoWay (fun i => (x i).norm^2) := by
  have := petit_ambient hx
  unfold norm; (set_option backward.isDefEq.respectTransparency false in
                have q17 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : A.Pt (v q1) ≍ A.Pt (v q2)) (q4 : HEq (α := OfNat (A.Pt (v q1)) (nat_lit 0)) Zero.toOfNat0 (β := OfNat (A.Pt (v q2)) (nat_lit 0)) Zero.toOfNat0) => have q15 := (fun
                  (q5 : ℕ) (q6 : ℕ) (q7 : q5 = q6) => have q13 := (fun (q8 : OfNat (A.Pt (v q1)) q5) (q9 : OfNat (A.Pt (v q1)) q5) (q10 : q8 ≍ q9) => have q11 := (@HEq.refl (A.Pt (v q1)) (@OfNat.ofNat (A.Pt (v q1)) q5 q8) :); (@Eq.ndrec
                  (OfNat (A.Pt (v q1)) q5) q8 (fun (self' : OfNat (A.Pt (v q1)) q5) => @HEq (A.Pt (v q1)) (@OfNat.ofNat (A.Pt (v q1)) q5 q8) (A.Pt (v q1)) (OfNat.ofNat q5)) q11 q9 (eq_of_heq q10) :) :); (@Eq.ndrec _ _ (fun (x16 : ℕ) =>
                  ∀ (self : OfNat (A.Pt (v q1)) q5), ∀ (self' : OfNat (A.Pt (v q1)) x16), (self ≍ self') → @HEq (A.Pt (v q1)) (OfNat.ofNat q5) (A.Pt (v q1)) (OfNat.ofNat x16)) q13 _ q7 :) :);
                  (@Eq.ndrec (Type 1) (A.Pt (v q1)) (fun (α' : Type 1) => ∀ (x14 : ℕ), ∀ (x15 : ℕ), (x14 = x15) → ∀ (self : OfNat (A.Pt (v q1)) x14), ∀ (self' : OfNat α' x15), (self ≍ self') → @HEq (A.Pt (v q1)) (OfNat.ofNat x14) α'
                     (OfNat.ofNat x15)) q15 (A.Pt (v q2)) (eq_of_heq q3) 0 0 (eq_of_heq (@HEq.refl ℕ 0)) Zero.toOfNat0 Zero.toOfNat0 q4 :)
                have q22 := fun (q18 : Obj.El I) (q19 : Obj.El I) (q20 : v q18 ≍ v q19) => @Eq.ndrec A.Obj (v q18) (fun a' => A.Pt (v q18) ≍ A.Pt a') (@HEq.refl (Type 1) (A.Pt (v q18))) (v q19) (eq_of_heq q20)
                have q23 := RichMeta.Knot.plug (OnKernel.all q22) (Petit.knotted this)
                have q35 := fun (q24 : Obj.El I) (q25 : Obj.El I) (q26 : A.Pt (v q24) ≍ A.Pt (v q25)) (q27 : HEq (α := Zero (A.Pt (v q24))) instZero (β := Zero (A.Pt (v q25))) instZero) => have q33 := (fun (q28 : Zero (A.Pt (v q24)))
                  (q29 : Zero (A.Pt (v q24))) (q30 : q28 ≍ q29) => have q31 := (@HEq.refl (OfNat (A.Pt (v q24)) 0) (@Zero.toOfNat0 (A.Pt (v q24)) q28) :); (@Eq.ndrec (Zero (A.Pt (v q24))) q28 (fun (x19 : Zero (A.Pt (v q24))) => @HEq (OfNat
                  (A.Pt (v q24)) 0) (@Zero.toOfNat0 (A.Pt (v q24)) q28) (OfNat (A.Pt (v q24)) 0) Zero.toOfNat0) q31 q29 (eq_of_heq q30) :) :);
                  (@Eq.ndrec (Type 1) (A.Pt (v q24)) (fun (α' : Type 1) => ∀ (inst : Zero (A.Pt (v q24))) (inst' : Zero α'), inst ≍ inst' → HEq (α := OfNat (A.Pt (v q24)) (nat_lit 0)) Zero.toOfNat0 (β := OfNat α'
                     (nat_lit 0)) Zero.toOfNat0) q33 (A.Pt (v q25)) (eq_of_heq q26) instZero instZero q27 :)
                have q40 := fun (q36 : Obj.El I) (q37 : Obj.El I) (q38 : v q36 ≍ v q37) => @Eq.ndrec A.Obj (v q36) (fun (V' : A.Obj) => HEq (α := Zero (A.Pt (v q36))) instZero (β := Zero (A.Pt V')) instZero) (@HEq.refl (Zero (A.Pt
                  (v q36))) instZero) (v q37) (eq_of_heq q38)
                have q41 := RichMeta.Knot.plug (OnKernel.all q40) (Petit.knotted this)
                have q42 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q35) q23) q41
                have q43 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q17) q23) q42
                have q52 := fun (q44 : Probe) => have q50 := (fun (q45 : Probe) (q46 : Obj.El (Arr q45.obj q44.obj)) (q47 : Obj.El q45.obj → Obj.El I) (q48 : Plot q47) => Plot.app (@legal_zero g A q45) (Plot.app
                  (Petit.legal this q45) q48) :); (@plot_fun q44 (fun i => Obj.El I) (fun i x => A.Pt (v x)) (internalSpace Dyn) A.ptSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => A.lawPt (v x)) (fun i i_1 => 0) q50 :)
                exact twoway_d_sq hx (rich_petit _ this (Petit.of_knotted q43 q52)))

theorem twoway_tail_sq (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    TwoWay (fun i => (x i).tail (y i) (t i)^2) := by unfold tail; (set_option backward.isDefEq.respectTransparency false in
                                                                   exact twoway_d_sq (rich_sup _ (rich_shift hx ht) hy) hy)

end Pt

-- Auxiliary for Law upgrades.
def ptClub (A : Arena g) : Club (Σ v : A.Obj, v.Pt) where
  member y := Richly (fun i => (y i).2)
  empty := by
    intro I y e
    refine A.rich_petit ?_ ?_
    all_goals
      refine ⟨legal_fun fun P f _ => ?_, .all fun i => (e ⟨i⟩).elim⟩
      exact Space.empty _ (fun ⟨p⟩ => e ⟨f p⟩) _
  pull f h hf := h.pull f hf
  split {_ x} p := Richly.split (x := fun i => (x i).2) p

end OAI.NumberTheory.RankCircuits.Arena
