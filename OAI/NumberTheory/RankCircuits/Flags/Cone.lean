-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Combine

/-!
# Cone operations on flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

instance : Add V.Flag := ⟨fun X Y =>
  X.combine Y (· + ·) ⟨fun h k => add_le_add h k, fun m n => m.add n, by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2)
                                                                           (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app
    (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)⟩⟩

def shift (X : V.Flag) (a : ℝˢ) (ma : G.Mod a) : V.Flag :=
  X.rescore (l := by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto a J))) (· + a) (fun _ _ h => add_le_add h le_rfl) (fun _ m => m.add ma)

/-- Multiply scores by max a 0. -/
def scale (X : V.Flag) (a : ℝˢ) (ma : G.Mod a) : V.Flag :=
  X.rescore (l := by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (max a 0)) J) a_1)) (fun x => max a 0 * x)
    (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..))
    (fun _ m => (ma.max G.mod_zero).mul m)

/-- Segment X→Y at clamped parameter. -/
def seg (X Y : V.Flag) (t : ℝˢ) :=
  X.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
          let q2 := max t 0
          let q3 := min q2 1
          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
          let q7 := Tropic.Step.one q6
          have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
          let q11 := Tropic.Op.sub q6 q7 q3
          let q12 := Tropic.Step.zero q6
          let q13 := Tropic.Op.sub q6 q2 q3
          let q14 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Op.sub q6 q2 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q12) fun h =>
            q2) (Tropic.fork q6 5 (fun h => q13) fun h => q3)) }
          have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 5 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q2 15 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
          have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) (Tropic.Op.subRow q6 q7 q3)
          have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
          have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 4 q2 15 rfl rfl)
            (@Tropic.Op.subRow q6 q2 _))) _ q17
          have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
          have q20 := Tropic.Lin.ofGood q6 q14 true q11 false q12 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q14 3 q12 15 rfl rfl) q19
          have q21 := Tropic.Lin.plus q6 q14 true q11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Lin.ofZero _ _ true q11 _ q18) (Tropic.Pack.spot
            (Nat.pow 15 3)) q20
          have q28 := Tropic.spot_intro q6 q14 2 (Tropic.Op.sub q6 q2 q12) 15 rfl rfl
          have q29 := Tropic.Lin.ofGood _ _ true q11 false _ _ q28 (Tropic.Op.maxY q6 t q12)
          have q38 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
          have q40 := fun (q1 : ¬Scale.Mod G (1 - q3)) => have q25 := (fun (q23 : ¬Tropic.Good q6 false false q13) => Tropic.Step.cmp_z q6 (Scale.v G) q11 q7 q1 (Tropic.Op.minComp _ _ q7 q23) :); have q26 := (Tropic.Step.of_zero _ _ true
            (Classical.byContradiction q25) :); have q27 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q14 5 q13 15 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q29 (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 5))) q27 :); have q34 := (fun (q32 : Tropic.Good q6 true true q11) => have q33 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.minY q6 q2 q7) q32 :); (Tropic.Step.cmp_z q6
            (Scale.v G) q11 q7 q1 q33 :) :); have q36 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q11 q7) => have q22 := (Tropic.Lin.ofSmall q6 q14 true q11 true q7 (Tropic.Pack.spot (Nat.pow 15 0))
            (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) q10 :); have q31 := (Tropic.Lin.plus q6 q14 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q22 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 5)))) q30 :); (Tropic.Lin.finish q6 q14 true q11 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q6 _ 1 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
            (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q31) 0 (@Tropic.checked q6 q14 _ 15 rfl rfl) q34 :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
            (Tropic.spot_intro q6 q14 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z q6 (Scale.v G) q11 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
            have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q11 15 rfl rfl) q1 q9 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
          exact Classical.byContradiction q40)) (1 - min (max t 0) 1) + Y.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := min (max t 0) 1
                                                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                let q6 := Tropic.Step.one q5
                                                                                have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                                let q10 := Tropic.Step.two q5
                                                                                let q11 := Tropic.Op.sub q5 q6 q2
                                                                                let q12 := Tropic.Step.zero q5
                                                                                let q13 := Tropic.Op.sub q5 (max t 0) q2
                                                                                let q14 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q11))
                                                                                                                   (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 (max t 0) q12) fun h => q12) (Tropic.fork q5 5 (fun h =>
                                                                                  max t 0) fun h => q13)) }
                                                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) (Tropic.Op.subRow q5 q6 q2)
                                                                                have q16 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                                have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 3 _ 15 rfl rfl) q12 _
                                                                                  (@Tropic.spot_intro q5 q14 4 q12 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ (@Tropic.Lin.rzPlus q5 q14 _
                                                                                  (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 6 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _
                                                                                  (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (Tropic.Lin.rzNeg _ _ _ q15))
                                                                                have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
                                                                                have q29 := Tropic.Lin.ofGood q5 q14 true q11 false q12 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q14 4 q12 15 rfl rfl) q28
                                                                                have q30 := Tropic.Lin.plus q5 q14 true q11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                  (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))
                                                                                  (Tropic.Lin.ofZero _ _ true q11 _ q27) (Tropic.Pack.spot (Nat.pow 15 4)) q29
                                                                                have q37 := Tropic.spot_intro q5 q14 3 (Tropic.Op.sub q5 (max t 0) q12) 15 rfl rfl
                                                                                have q38 := Tropic.Lin.ofGood _ _ true q11 false _ _ q37 (Tropic.Op.maxY q5 t q12)
                                                                                have q49 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                                have q51 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q14 _ _ q6 _
                                                                                  (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q14 _ q10 q2 _
                                                                                  (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q17 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _))
                                                                                  (@Tropic.checked q5 q14 _ 15 rfl rfl)) :); have q20 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q19 :);
                                                                                  have q24 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 q11) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) q9 :);
                                                                                  have q22 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q20 (Tropic.Pack.spot (Nat.pow 15 2)) q21 :);
                                                                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q22) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl)
                                                                                  (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
                                                                                  (Scale.v G)) :); have q34 := (fun (q32 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
                                                                                  (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Op.minComp _ _ q6 q32) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :);
                                                                                  have q36 := (Tropic.Lin.ofGood q5 q14 true q11 true q13 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q14 6 q13 15 rfl rfl) q35 :);
                                                                                  have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q36 :); have q44 := (fun
                                                                                  (q41 : Tropic.Good q5 true true q11) => have q42 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.minY q5 (max t 0) q6) q41 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                  (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q42 :) :); have q46 := (fun (q26 : ¬Tropic.Cmp q5 q10 q11 q6) =>
                                                                                  have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) q26 :); have q40 := (Tropic.Lin.plus q5 q14 true q11
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q31 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 6)))) q39 :); (Tropic.Lin.finish q5 q14 true q11 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl)
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                  (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))
                                                                                  (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl) q44 :) :);
                                                                                  have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                                                                                  have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl)
                                                                                  (Classical.byContradiction q46) q47 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                  (Tropic.spot_intro q5 q14 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q48) q49 :);
                                                                                  (Tropic.Mag.finish _ _ q50 :)
                                                                                exact Classical.byContradiction q51)) (min (max t 0) 1)

/-- Clip to [a,b]; constant b when a > b. -/
def clamp (X : V.Flag) (a b : ℝˢ)
    (ma : G.Mod a) (mb : G.Mod b) :=
  (X ⊔ V.const a ma) ⊓ V.const b mb

def clip (X : V.Flag) (b : ℝˢ) (mb : G.Mod b) := X.clamp (-b) b mb.neg mb

set_option maxRecDepth 100000 in
theorem legal_add : Legal (fun (V : C.Obj) (X Y : V.Flag) => X + Y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q10 := space C
                                                                                    let q22 := fixed ℝ
                                                                                    let q24 := internalSpace Dyn
                                                                                    have q47 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
                                                                                    have q48 := @covariant_swap_add_of_covariant_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q47)
                                                                                    have q50 := fun {q41 : NSA.Obj.El q22} {q42 : NSA.Obj.El q22} {q43 : NSA.Obj.El q22} {q44 : NSA.Obj.El q22} (q45 : q41 ≤ q43) (q46 : q42 ≤ q44) =>
                                                                                      @add_le_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q47) q48 _ _ _ _ q45 q46
                                                                                    have q55 := fun {q51 : NSA.Obj.El q22} {q52 : NSA.Obj.El q22} (q53 : Scale.Mod G q51) (q54 : Scale.Mod G q52) => Scale.Mod.add q53 q54
                                                                                    have q76 := fun (q56 : Probe) => have q74 := (fun (q57 : Probe) (q58 : NSA.Obj.El (Arr q57.obj q56.obj)) (q59 : NSA.Obj.El q57.obj → NSA.Obj.El q22)
                                                                                      (q60 : Plot q59) => have q72 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q57.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El q22)
                                                                                      (q64 : Plot q63) => have q67 := (fun (q65 : NSA.Obj.El q61.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q59 (ieval q62 q65)) (q63 q65) :);
                                                                                      have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q61 :); have q69 := (Plot.app
                                                                                      (@legal_ieval_const q61.obj q57.obj q62 q61) (plot_id q61) :); have q70 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q68 (Plot.app
                                                                                      (Plot.asLegal q60 q61) q69) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q70 q64) :) :); (@plot_fun q57 (fun i =>
                                                                                      NSA.Obj.El q22) (fun i x => NSA.Obj.El q22) q24 q24 (fun i => instLawElInternalSpaceDyn q22) (fun i x => instLawElInternalSpaceDyn q22) (fun i x2 =>
                                                                                      q59 i + x2) q72 :) :); (@plot_fun q56 (fun i => NSA.Obj.El q22) (fun i x => NSA.Obj.El q22 → NSA.Obj.El q22) q24 (Space.hom q24 q24) (fun i =>
                                                                                                                instLawElInternalSpaceDyn q22) (fun i x => instLawForallHom) (fun i x1 x2 => x1 + x2) q74 :)
                                                                                    exact fun (q1 : Probe) => have q83 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                      have q81 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) =>
                                                                                      have q79 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q6.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Flag (q4 (ieval q7 (ieval q12 j))))
                                                                                      (q14 : Plot q13) => have q15 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q11) (plot_id q11) :); have q16 := (Plot.app
                                                                                      (@legal_ieval_const q6.obj q2.obj q7 q11) q15 :); have q17 := (Plot.app (@legal_combine G κ C q11) (Plot.app (Plot.asLegal q5 q11) q16) :);
                                                                                      have q18 := (Plot.app q17 (Plot.app (Plot.asLegal q9 q11) q15) :); have q38 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q11.obj))
                                                                                      (q21 : NSA.Obj.El q19.obj → NSA.Obj.El q22) (q23 : Plot q21) => have q36 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q19.obj))
                                                                                      (q27 : NSA.Obj.El q25.obj → NSA.Obj.El q22) (q28 : Plot q27) => have q31 := (fun (q29 : NSA.Obj.El q25.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q21
                                                                                      (ieval q26 q29)) (q27 q29) :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :); have q33 := (Plot.app
                                                                                      (@legal_ieval_const q25.obj q19.obj q26 q25) (plot_id q25) :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q32 (Plot.app
                                                                                      (Plot.asLegal q23 q25) q33) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q34 q28) :) :); (@plot_fun q19 (fun i =>
                                                                                      NSA.Obj.El q22) (fun i x => NSA.Obj.El q22) q24 q24 (fun i => instLawElInternalSpaceDyn q22) (fun i x => instLawElInternalSpaceDyn q22) (fun i x2 =>
                                                                                      q21 i + x2) q36 :) :); have q39 := (@plot_fun q11 (fun i => NSA.Obj.El q22) (fun i x => NSA.Obj.El q22 → NSA.Obj.El q22) q24 (Space.hom q24 q24) (fun i =>
                                                                                      instLawElInternalSpaceDyn q22) (fun i x => instLawForallHom) (fun i x1 x2 => x1 + x2) q38 :); have q77 := (fun (q40 : NSA.Obj.El q11.obj) => CanCombine.mk
                                                                                      @q50 @q55 q76 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q18 q14) q39) q77 (@plot_proof q11 _ q77) :) :); (@plot_fun q6 (fun i => Flag (q4
                                                                                      (ieval q7 i))) (fun i x => Flag (q4 (ieval q7 i))) q10 q10 (fun i => instLawSpace) (fun i x => instLawSpace) (fun i Y => q8 i + Y) q79 :) :);
                                                                                      (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x => Flag (q4 i) → Flag (q4 i)) q10 (Space.hom q10 q10) (fun i => instLawSpace) (fun i x => instLawForallHom)
                                                                                      (fun i X Y => X + Y) q81 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → Flag x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                                         (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q10 (Space.hom q10 q10)) (fun i =>
                                                                                                                         instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i V X Y => X + Y) q83 :))
set_option maxRecDepth 100000 in
theorem legal_shift : Legal (@shift G κ C) := by unfold shift; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q13 := fixed ℝ
                                                                         let q15 := internalSpace Dyn
                                                                         have q42 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
                                                                         have q43 := @covariant_swap_add_of_covariant_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q42)
                                                                         have q72 := @Scale.Mod.add G
                                                                         let q77 := Space.hom q15 (Space.hom (trivialSpace Unit) (space C))
                                                                         exact fun (q1 : Probe) => have q79 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q76 := (fun
                                                                           (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) => have q74 := (fun (q10 : Probe)
                                                                           (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El q13) (q14 : Plot q12) => have q71 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                           (Arr q16.obj q10.obj)) (q18 : ∀ (j : NSA.Obj.El q16.obj), Scale.Mod G (q12 (ieval q17 j))) (q19 : Plot q18) => have q20 := (Plot.app
                                                                           (@legal_ieval_const q16.obj q10.obj q17 q16) (plot_id q16) :); have q21 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q16) q20 :); have q22 := (Plot.app
                                                                           (@legal_ieval_const q6.obj q2.obj q7 q16) q21 :); have q23 := (Plot.app (@legal_rescore G κ C q16) (Plot.app (Plot.asLegal q5 q16) q22) :); have q24 := (Plot.app q23
                                                                           (Plot.app (Plot.asLegal q9 q16) q21) :); have q36 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q16.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El q13)
                                                                           (q28 : Plot q27) => have q31 := (fun (q29 : NSA.Obj.El q25.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q27 q29) (q12 (ieval q17 (ieval q26 q29))) :);
                                                                           have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :); have q33 := (Plot.app
                                                                           (@legal_ieval_const q25.obj q16.obj q26 q25) (plot_id q25) :); have q34 := (Plot.app (@legal_ieval_const q16.obj q10.obj q17 q25) q33 :);
                                                                           have q35 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q32 q28) (Plot.app (Plot.asLegal q14 q25) q34) :);
                                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q35 :) :); have q37 := (@plot_fun q16 (fun i => NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i =>
                                                                           instLawElInternalSpaceDyn q13) (fun i x => instLawElInternalSpaceDyn q13) (fun i x => x + q12 (ieval q17 i)) q36 :); have q47 := (fun (q38 : NSA.Obj.El q16.obj) =>
                                                                           have q44 := (@le_rfl (NSA.Obj.El q13) instPreorderHy (q12 (ieval q17 q38)) :); (fun (q39 : NSA.Obj.El q13) (q40 : NSA.Obj.El q13) (q41 : q39 ≤ q40) =>
                                                                           @add_le_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q42) q43 _ _ _ _ q41 q44 :) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q24 q37) q47
                                                                           (@plot_proof q16 _ q47) :); have q52 := (fun (q49 : NSA.Obj.El q16.obj) (q50 : NSA.Obj.El q13) (q51 : Scale.Mod G q50) => Scale.Mod.add q51 (q18 q49) :);
                                                                           have q53 := (@Plot.app _ _ _ _ _ _ _ _ q48 q52 (@plot_proof q16 _ q52) :); have q69 := (fun (q54 : NSA.Obj.El q16.obj) => fun (q55 : Probe) => have q66 := (fun
                                                                           (q56 : Probe) (q57 : NSA.Obj.El (Arr q56.obj q55.obj)) (q58 : NSA.Obj.El q56.obj → NSA.Obj.El q13) (q59 : Plot q58) => have q62 := (fun (q60 : NSA.Obj.El q56.obj) =>
                                                                           @instAddHy._proof_1 ℝ Real.instAdd (q58 q60) (q12 (ieval q17 q54)) :); have q63 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                           (Option Unit))) Transfer.Prog.empty q56 :); have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl q13) (q12 (ieval q17 q54)) q56 :);
                                                                           have q65 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q63 q59) q64 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q65 :) :);
                                                                           (@plot_fun q55 (fun i => NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i => instLawElInternalSpaceDyn q13) (fun i x => instLawElInternalSpaceDyn q13)
                                                                           (fun i x => x + q12 (ieval q17 q54)) q66 :) :); (@Plot.app _ _ _ _ _ _ _ _ q53 q69 (@plot_proof q16 _ q69) :) :); (@plot_fun q10 (fun i => Scale.Mod G (q12 i))
                                                                           (fun i x => Flag (q4 (ieval q7 (ieval q11 i)))) (trivialSpace Unit) (space C) (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q12 i))) (fun i x => instLawSpace)
                                                                           (fun i ma => rescore (q8 (ieval q11 i)) (fun x => x + q12 i) (shift._proof_2 (q12 i)) (fun x m => q72 m ma) (shift._proof_1 (q12 i))) q71 :) :); (@plot_fun q6
                                                                           (fun i => NSA.Obj.El q13) (fun i x => Scale.Mod G x → Flag (q4 (ieval q7 i))) q15 (Space.hom (trivialSpace Unit) (space C)) (fun i => instLawElInternalSpaceDyn q13)
                                                                           (fun i x => instLawForallHom) (fun i a ma => rescore (q8 i) (fun x => x + a) (shift._proof_2 a) (fun x m => q72 m ma) (shift._proof_1 a)) q74 :) :); (@plot_fun q2
                                                                           (fun i => Flag (q4 i)) (fun i x => (a : NSA.Obj.El q13) → Scale.Mod G a → Flag (q4 i)) (space C) q77 (fun i => instLawSpace) (fun i x => instLawForallHom)
                                                                           (fun i X a ma => rescore X (fun x => x + a) (shift._proof_2 a) (fun x m => q72 m ma) (shift._proof_1 a)) q76 :) :);
                                                                           (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → (a : NSA.Obj.El q13) → Scale.Mod G a → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                              (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom (space C) q77) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom)
                                                                              (fun i {V} X a ma => rescore X (fun x => x + a) (shift._proof_2 a) (fun x m => q72 m ma) (shift._proof_1 a)) q79 :))
set_option maxRecDepth 100000 in
theorem legal_scale : Legal (@scale G κ C) := by unfold scale; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q13 := fixed ℝ
                                                                         let q15 := internalSpace Dyn
                                                                         have q48 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         have q49 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q48)
                                                                         have q71 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                         have q85 := fun (q80 : NSA.Obj.El q13) (q81 : Scale.Mod G q80) (q82 : NSA.Obj.El q13) (q83 : Scale.Mod G q82) => Scale.Mod.mul (Scale.Mod.max q81
                                                                           (Scale.mod_zero G)) q83
                                                                         let q90 := Space.hom q15 (Space.hom (trivialSpace Unit) (space C))
                                                                         exact fun (q1 : Probe) => have q92 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q89 := (fun
                                                                           (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) => have q87 := (fun (q10 : Probe)
                                                                           (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El q13) (q14 : Plot q12) => have q79 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                           (Arr q16.obj q10.obj)) (q18 : ∀ (j : NSA.Obj.El q16.obj), Scale.Mod G (q12 (ieval q17 j))) (q19 : Plot q18) => have q20 := (Plot.app
                                                                           (@legal_ieval_const q16.obj q10.obj q17 q16) (plot_id q16) :); have q21 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q16) q20 :); have q22 := (Plot.app
                                                                           (@legal_ieval_const q6.obj q2.obj q7 q16) q21 :); have q23 := (Plot.app (@legal_rescore G κ C q16) (Plot.app (Plot.asLegal q5 q16) q22) :); have q24 := (Plot.app q23
                                                                           (Plot.app (Plot.asLegal q9 q16) q21) :); have q42 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q16.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El q13)
                                                                           (q28 : Plot q27) => have q31 := (fun (q29 : NSA.Obj.El q25.obj) => @instMulHy._proof_1 ℝ Real.instMul (max (q12 (ieval q17 (ieval q26 q29))) 0) (q27 q29) :);
                                                                           have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :); have q35 := (fun (q33 : NSA.Obj.El q25.obj) =>
                                                                           @instMaxHy._proof_1 ℝ Real.instMax (q12 (ieval q17 (ieval q26 q33))) 0 :); have q36 := (Plot.app (@legal_ieval_const q25.obj q16.obj q26 q25) (plot_id q25) :);
                                                                           have q37 := (Plot.app (@legal_ieval_const q16.obj q10.obj q17 q25) q36 :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q32 (Plot.app
                                                                           (Plot.asLegal q14 q25) q37) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q38 (@legal_auto _ _ _ (NSA.instAllLegalEl q13) 0 q25) :);
                                                                           have q40 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q32 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q39) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q31
                                                                           (Transfer.Prog.plot_push _ (fun ρ => ℝ) q40 q28) :) :); have q43 := (@plot_fun q16 (fun i => NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i =>
                                                                           instLawElInternalSpaceDyn q13) (fun i x => instLawElInternalSpaceDyn q13) (fun i x => max (q12 (ieval q17 i)) 0 * x) q42 :); have q53 := (fun
                                                                           (q44 : NSA.Obj.El q16.obj) => have q50 := (@le_max_right (NSA.Obj.El q13) instLinearOrderHy (q12 (ieval q17 q44)) 0 :); (fun (q45 : NSA.Obj.El q13)
                                                                           (q46 : NSA.Obj.El q13) (q47 : q45 ≤ q46) => @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q49 q47 q50 :) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q24 q43) q53
                                                                           (@plot_proof q16 _ q53) :); have q60 := (fun (q55 : NSA.Obj.El q16.obj) => fun (q56 : NSA.Obj.El q13) (q57 : Scale.Mod G q56) => Scale.Mod.mul (Scale.Mod.max
                                                                           (q18 q55) (Scale.mod_zero G)) q57 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ q54 q60 (@plot_proof q16 _ q60) :);
                                                                           have q77 : (∀ (q62 : NSA.Obj.El q16.obj) (q63 : Probe), Plot fun (i : NSA.Obj.El q63.obj) (x : NSA.Obj.El q13) => max (q12 (ieval q17 q62)) (OfNat.ofNat
                                                                             (nat_lit 0)) * x) := (fun (q62 : NSA.Obj.El q16.obj) => let q69 := (max (q12 (ieval q17 q62)) 0 :); (fun (q63 : Probe) => have q74 := (fun (q64 : Probe)
                                                                           (q65 : NSA.Obj.El (Arr q64.obj q63.obj)) (q66 : NSA.Obj.El q64.obj → NSA.Obj.El q13) (q67 : Plot q66) => have q70 := (fun (q68 : NSA.Obj.El q64.obj) =>
                                                                           @instMulHy._proof_1 ℝ Real.instMul q69 (q66 q68) :); have q72 := (@legal_auto _ _ _ q71 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                           ℝ) q13 Transfer.Prog.empty q69) q64 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q72 q67) :) :); (@plot_fun q63 (fun i =>
                                                                           NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i => instLawElInternalSpaceDyn q13) (fun i x => instLawElInternalSpaceDyn q13) (fun i x =>
                                                                           q69 * x) q74 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q61 q77 (@plot_proof q16 _ q77) :) :); (@plot_fun q10 (fun i => Scale.Mod G (q12 i)) (fun i x => Flag (q4 (ieval q7
                                                                           (ieval q11 i)))) (trivialSpace Unit) (space C) (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q12 i))) (fun i x => instLawSpace) (fun i ma => rescore (q8
                                                                           (ieval q11 i)) (fun x => max (q12 i) 0 * x) (scale._proof_2 (q12 i)) (q85 (q12 i) ma) (scale._proof_1 (q12 i))) q79 :) :); (@plot_fun q6 (fun i => NSA.Obj.El q13)
                                                                           (fun i x => Scale.Mod G x → Flag (q4 (ieval q7 i))) q15 (Space.hom (trivialSpace Unit) (space C)) (fun i => instLawElInternalSpaceDyn q13) (fun i x =>
                                                                           instLawForallHom) (fun i a ma => rescore (q8 i) (fun x => max a 0 * x) (scale._proof_2 a) (q85 a ma) (scale._proof_1 a)) q87 :) :); (@plot_fun q2 (fun i => Flag
                                                                           (q4 i)) (fun i x => (a : NSA.Obj.El q13) → Scale.Mod G a → Flag (q4 i)) (space C) q90 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X a ma =>
                                                                           rescore X (fun x => max a 0 * x) (scale._proof_2 a) (q85 a ma) (scale._proof_1 a)) q89 :) :);
                                                                           (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → (a : NSA.Obj.El q13) → Scale.Mod G a → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                              (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom (space C) q90) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom)
                                                                              (fun i {V} X a ma => rescore X (fun x => max a 0 * x) (scale._proof_2 a) (q85 a ma) (scale._proof_1 a)) q92 :))
set_option maxRecDepth 100000 in
theorem legal_seg : Legal (@seg G κ C) := by unfold seg; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q17 := fixed ℝ
                                                                   have q28 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                   have q46 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q47 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q46 }
                                                                   let q48 := Tropic.Step.one q47
                                                                   have q50 := fun (q45 : Tropic.Good q47 false false q48) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q45)
                                                                   let q52 := Tropic.Step.two q47
                                                                   let q54 := fun (h : ℕ) => q48
                                                                   let q55 := Tropic.Step.zero q47
                                                                   let q56 := fun (h : ℕ) => q55
                                                                   have q64 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q55)
                                                                   have q170 : (∀ (q136 : NSA.Obj.El q17), Scale.Mod G (1 - min (max q136 0) 1)) := fun (q136 : NSA.Obj.El q17) => let q138 := (max q136 0 :); let q139 := (min q138 1 :);
                                                                     let q141 := (Tropic.Op.sub q47 q48 q139 :); let q142 := (Tropic.Op.sub q47 q138 q139 :); have q143 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) 5 q142 15 rfl rfl :); have q144 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) 6 q139 15 rfl rfl :); have q145 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) 4 q138 15 rfl rfl :);
                                                                     have q146 := (Tropic.Lin.radd _ _ _ _ q143 _ _ q144 _ _ q145 (Tropic.Op.subRow q47 q138 q139) :); have q147 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q47 _ q141 _
                                                                     (@Tropic.spot_intro q47 _ 1 q141 15 rfl rfl) q139 _ q144 q48 _ (@Tropic.spot_intro q47 _ 0 q48 15 rfl rfl) (@Tropic.Op.subRow q47 q48 q139)) :);
                                                                     have q148 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q47 _ _ (@Tropic.Lin.radd q47 _ _ _ (@Tropic.spot_intro q47 _ 2 _ 15 rfl rfl) q55 _
                                                                     (@Tropic.spot_intro q47 _ 3 q55 15 (@Eq.refl (Hy ℝ) q55) rfl) q138 _ (@Tropic.spot_intro q47 _ 4 q138 15 rfl rfl) (@Tropic.Op.subRow q47 q138 q55))) _
                                                                     (Tropic.Lin.rzPlus _ _ _ q146 _ q147) :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q141 _ q148) (Tropic.Pack.spot (Nat.pow 15 3))
                                                                     (@Tropic.Lin.ofGood q47 _ _ q141 _ q55 _ (@Tropic.spot_intro q47 _ 3 q55 15 (@Eq.refl (Hy ℝ) q55) rfl) q64) :); have q154 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) 2 (Tropic.Op.sub q47 q138 q55) 15 rfl rfl :);
                                                                     have q155 := (Tropic.Lin.ofGood _ _ true q141 false _ _ q154 (Tropic.Op.maxY q47 q136 q55) :); have q157 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) 0 q48 15 rfl rfl :); have q165 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) 1 q141 15 rfl rfl :); have q167 := (Tropic.checked q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 15 1))))) 15 rfl rfl :); have q169 := (fun (q137 : ¬Scale.Mod G (1 - q139)) => have q152 := (fun (q150 : ¬Tropic.Good q47 false false q142) =>
                                                                     Tropic.Step.cmp_z q47 (Scale.v G) q141 q48 q137 (Tropic.Op.minComp q47 q138 q48 q150) :); have q153 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q152) :);
                                                                     have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                                                     (Tropic.Lin.ofGood _ _ _ q141 _ _ _ q143 q153) :); have q162 := (fun (q159 : Tropic.Good q47 true true q141) => have q160 := (Tropic.Step.sign_zero _ q141
                                                                     (Tropic.Op.minY q47 q138 q48) q159 :); (Tropic.Step.cmp_z q47 (Scale.v G) q141 q48 q137 q160 :) :); have q164 := (fun (q140 : ¬Tropic.Cmp q47 q52 q141 q48) =>
                                                                     have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q157 q140) _ q156 :);
                                                                     (Tropic.Lin.finish q47 ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q141) fun h => Tropic.Op.sub q47 q138 q55))
                                                                                                 (Tropic.fork q47 4 (Tropic.fork q47 3 q56 fun h => q138) (Tropic.fork q47 5 (fun h => q142) fun h => q139)) }) true q141 true (Tropic.Pack.spot
                                                                     (Nat.pow 15 1)) (@Tropic.spot_intro q47 _ 1 q141 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))
                                                                     (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q158) 0 (@Tropic.checked q47 _ _ 15 rfl rfl) q162 :) :);
                                                                     have q166 := (Tropic.Mag.weak _ _ _ _ _ _ q165 _ _ q157 (Classical.byContradiction q164) (Tropic.Step.cmp_z q47 (Scale.v G) q141 q48 q137) (Tropic.Mag.twoMark q47
                                                                     (Scale.v G)) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ q157 _ _ q165 q137 q50 _ q166 q167 :); (Tropic.Mag.finish _ _ q168 :) :); (Classical.byContradiction q169 :)
                                                                   have q214 : (∀ (q171 : NSA.Obj.El q17), Scale.Mod G (min (max q171 0) 1)) := fun (q171 : NSA.Obj.El q17) => let q173 := (max q171 0 :); let q174 := (min q173 1 :);
                                                                     let q176 := (Tropic.Op.sub q47 q48 q174 :); let q177 := (Tropic.Op.sub q47 q173 q174 :); have q178 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q174) fun h => q176)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q173 q55) q56) (Tropic.fork q47 5 (fun h => q173) fun h => q177)) }) 2 q176 15 rfl rfl :); have q179 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q174) fun h => q176)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q173 q55) q56) (Tropic.fork q47 5 (fun h => q173) fun h => q177)) }) 1 q174 15 rfl rfl :); have q180 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q174) fun h => q176)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q173 q55) q56) (Tropic.fork q47 5 (fun h => q173) fun h => q177)) }) 0 q48 15 rfl rfl :); have q181 := (Tropic.Lin.radd _ _ _ _ q178 _ _ q179 _ _ q180
                                                                     (Tropic.Op.subRow q47 q48 q174) :); have q182 := (Tropic.Lin.ofZero _ _ false q174 _ (Tropic.Lin.rzNeg _ _ _ q181) :); have q193 := (Tropic.Lin.rzPlus _ _ _
                                                                     (@Tropic.Lin.rzNeg q47 _ _ (@Tropic.Lin.radd q47 _ _ _ (@Tropic.spot_intro q47 _ 3 _ 15 rfl rfl) q55 _ (@Tropic.spot_intro q47 _ 4 q55 15 (@Eq.refl (Hy ℝ) q55) rfl) q173 _
                                                                     (@Tropic.spot_intro q47 _ 5 q173 15 rfl rfl) (@Tropic.Op.subRow q47 q173 q55))) _ (@Tropic.Lin.rzPlus q47 _ _ (@Tropic.Lin.radd q47 _ q177 _
                                                                     (@Tropic.spot_intro q47 _ 6 q177 15 rfl rfl) q174 _ q179 q173 _ (@Tropic.spot_intro q47 _ 5 q173 15 rfl rfl) (@Tropic.Op.subRow q47 q173 q174)) _
                                                                     (Tropic.Lin.rzNeg _ _ _ q181)) :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q176 _ q193) (Tropic.Pack.spot (Nat.pow 15 4))
                                                                     (@Tropic.Lin.ofGood q47 _ _ q176 _ q55 _ (@Tropic.spot_intro q47 _ 4 q55 15 (@Eq.refl (Hy ℝ) q55) rfl) q64) :); have q199 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q174) fun h => q176)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q173 q55) q56) (Tropic.fork q47 5 (fun h => q173) fun h => q177)) }) 6 q177 15 rfl rfl :); have q200 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q174) fun h => q176)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q173 q55) q56) (Tropic.fork q47 5 (fun h => q173) fun h => q177)) }) 3 (Tropic.Op.sub q47 q173 q55) 15 rfl rfl :);
                                                                     have q201 := (Tropic.Lin.ofGood _ _ true q176 false _ _ q200 (Tropic.Op.maxY q47 q171 q55) :); have q213 := (fun (q172 : ¬Scale.Mod G q174) => have q185 := (fun
                                                                     (q183 : Tropic.Cmp q47 q52 q174 q48) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q47 _ _ _ q48 _ q180 q174 _ q179 q172 q50 _
                                                                     (@Tropic.Mag.weak q47 _ _ q52 q174 _ q179 q48 _ q180 q183 (@Tropic.Step.cmp_z q47 _ q174 q48 q172) (Tropic.Mag.twoMark q47 (Scale.v G)))
                                                                     (@Tropic.checked q47 _ _ 15 rfl rfl)) :); have q186 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q180 q185 :); have q190 := (fun (q175 : ¬Tropic.Cmp q47 q52 q174 q176) =>
                                                                     have q187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q178 q175 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q186
                                                                     (Tropic.Pack.spot (Nat.pow 15 2)) q187 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q47 _ 1 q174 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q182 _ q188) 0
                                                                     (@Tropic.checked q47 _ _ 15 rfl rfl) (Tropic.Step.cmp_z q47 (Scale.v G) q174 q48 q172) :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ q179 _ _ q178
                                                                     (Classical.byContradiction q190) (Tropic.Step.cmp_z q47 (Scale.v G) q174 q48 q172) (Tropic.Mag.twoMark q47 (Scale.v G)) :); have q197 := (fun
                                                                     (q195 : ¬Tropic.Good q47 false false q177) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) (Tropic.Step.cmp_z q47 (Scale.v G) q174 q48 q172)
                                                                     (Tropic.Op.minComp q47 q173 q48 q195) :); have q198 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q197) :); have q202 := (Tropic.Lin.plus _ _ _ _
                                                                     (Tropic.Pack.spot (Nat.pow 15 3)) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q176 _ _ _ q199 q198) :); have q207 := (fun
                                                                     (q204 : Tropic.Good q47 true true q176) => have q205 := (Tropic.Step.sign_zero _ q176 (Tropic.Op.minY q47 q173 q48) q204 :); (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q190) (Tropic.Step.cmp_z q47 (Scale.v G) q174 q48 q172) q205 :) :); have q209 := (fun (q192 : ¬Tropic.Cmp q47 q52 q176 q48) =>
                                                                     have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q180 q192) _ q202 :);
                                                                     (Tropic.Lin.finish q47 ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q174) fun h => q176)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 (fun h => Tropic.Op.sub q47 q173 q55) q56) (Tropic.fork q47 5 (fun h => q173) fun h => q177)) }) true q176 true (Tropic.Pack.spot (Nat.pow 15 2)) q178
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                     (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                                     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
                                                                     (Tropic.Lin.plus _ _ _ _ _ q194 _ q203) 0 (@Tropic.checked q47 _ _ 15 rfl rfl) q207 :) :); have q210 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190)
                                                                     (Tropic.Step.cmp_z q47 (Scale.v G) q174 q48 q172) :); have q211 := (Tropic.Mag.weak _ _ _ _ _ _ q178 _ _ q180 (Classical.byContradiction q209) q210 (Tropic.Mag.twoMark q47
                                                                     (Scale.v G)) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q47 _ 0 q48 15 rfl rfl) _ _ (@Tropic.spot_intro q47 _ 1 q174 15 rfl rfl) q172 q50 _
                                                                     (Tropic.Mag.plus _ _ _ _ q191 _ q211) (@Tropic.checked q47 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); (Classical.byContradiction q213 :)
                                                                   let q219 := Space.hom (space C) (Space.hom (internalSpace Dyn) (space C))
                                                                   exact fun (q1 : Probe) => have q221 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q218 := (fun
                                                                     (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) => have q216 := (fun (q10 : Probe)
                                                                     (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : (j : NSA.Obj.El q10.obj) → Flag (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q135 := (fun (q14 : Probe)
                                                                     (q15 : NSA.Obj.El (Arr q14.obj q10.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El q17) (q18 : Plot q16) => have q19 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q14)
                                                                     (plot_id q14) :); have q20 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q14) q19 :); have q21 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q14) q20 :);
                                                                     have q22 := (Plot.app (@legal_add G κ C q14) (Plot.app (Plot.asLegal q5 q14) q21) :); have q23 := (Plot.app (@legal_scale G κ C q14) (Plot.app
                                                                     (Plot.asLegal q5 q14) q21) :); have q24 := (Plot.app q23 (Plot.app (Plot.asLegal q9 q14) q20) :); have q27 := (fun (q25 : NSA.Obj.El q14.obj) =>
                                                                     @instSubHy._proof_1 ℝ Real.instSub 1 (min (max (q16 q25) 0) 1) :); have q29 := (@legal_auto _ _ _ q28 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                     ℝ) q17 Transfer.Prog.empty 1) q14 :); have q32 := (fun (q30 : NSA.Obj.El q14.obj) => @instMinHy._proof_1 ℝ Real.instMin (max (q16 q30) 0) 1 :);
                                                                     have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q14 :); have q35 := (fun (q34 : NSA.Obj.El q14.obj) =>
                                                                     @instMaxHy._proof_1 ℝ Real.instMax (q16 q34) 0 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q33 q18) (@legal_auto _ _ _
                                                                     (NSA.instAllLegalEl q17) 0 q14) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q33 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q36) :);
                                                                     have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q37 (@legal_auto _ _ _ (NSA.instAllLegalEl q17) 1 q14) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q29
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q38) :); have q40 := (Plot.app q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q39) :);
                                                                     have q87 : (∀ (q41 : NSA.Obj.El q14.obj), Scale.Mod G (1 - min (max (q16 q41) 0) 1)) := (fun (q41 : NSA.Obj.El q14.obj) => let q43 := (max (q16 q41) 0 :);
                                                                     let q44 := (min q43 1 :); let q53 := (Tropic.Op.sub q47 q48 q44 :); let q57 := (Tropic.Op.sub q47 q43 q44 :); have q58 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 5 q57 15 rfl rfl :); have q59 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 6 q44 15 rfl rfl :); have q60 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 4 q43 15 rfl rfl :); have q61 := (Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60
                                                                     (Tropic.Op.subRow q47 q43 q44) :); have q62 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q47 _ q53 _ (@Tropic.spot_intro q47 _ 1 q53 15 rfl rfl) q44 _ q59 q48 _
                                                                     (@Tropic.spot_intro q47 _ 0 q48 15 rfl rfl) (@Tropic.Op.subRow q47 q48 q44)) :); have q63 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q47 _ _
                                                                     (@Tropic.Lin.radd q47 _ _ _ (@Tropic.spot_intro q47 _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q47 _ 3 _ 15 rfl rfl) q43 _ (@Tropic.spot_intro q47 _ 4 q43 15 rfl rfl)
                                                                     (@Tropic.Op.subRow q47 q43 _))) _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62) :); have q65 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 3 q55 15 rfl rfl :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (Tropic.Lin.ofZero _ _ true q53 _ q63) (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Lin.ofGood _ _ _ q53 _ _ _ q65 q64) :); have q71 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 2 (Tropic.Op.sub q47 q43 q55) 15 rfl rfl :);
                                                                     have q72 := (Tropic.Lin.ofGood _ _ true q53 false _ _ q71 (Tropic.Op.maxY q47 (q16 q41) q55) :); have q74 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 0 q48 15 rfl rfl :); have q82 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) 1 q53 15 rfl rfl :); have q84 := (Tropic.checked q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 15 1))))) 15 rfl rfl :); have q86 := (fun (q42 : ¬Scale.Mod G (1 - q44)) => have q69 := (fun (q67 : ¬Tropic.Good q47 false false q57) => Tropic.Step.cmp_z q47
                                                                     (Scale.v G) q53 q48 q42 (Tropic.Op.minComp q47 q43 q48 q67) :); have q70 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q69) :);
                                                                     have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                                                     (Tropic.Lin.ofGood _ _ _ q53 _ _ _ q58 q70) :); have q79 := (fun (q76 : Tropic.Good q47 true true q53) => have q77 := (Tropic.Step.sign_zero _ q53
                                                                     (Tropic.Op.minY q47 q43 q48) q76 :); (Tropic.Step.cmp_z q47 (Scale.v G) q53 q48 q42 q77 :) :); have q81 := (fun (q51 : ¬Tropic.Cmp q47 q52 q53 q48) =>
                                                                     have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q74 q51) _ q73 :); (Tropic.Lin.finish q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q53) fun h => Tropic.Op.sub q47 q43 q55)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 q56 fun h => q43) (Tropic.fork q47 5 (fun h => q57) fun h => q44)) }) true q53 true (Tropic.Pack.spot (Nat.pow 15 1))
                                                                     (@Tropic.spot_intro q47 _ 1 q53 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.spot
                                                                     (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q75) 0 (@Tropic.checked q47 _ _ 15 rfl rfl) q79 :) :);
                                                                     have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q82 _ _ q74 (Classical.byContradiction q81) (Tropic.Step.cmp_z q47 (Scale.v G) q53 q48 q42) (Tropic.Mag.twoMark q47
                                                                     (Scale.v G)) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _ q82 q42 q50 _ q83 q84 :); (Tropic.Mag.finish _ _ q85 :) :); (Classical.byContradiction q86 :) :);
                                                                     have q88 := (@Plot.app _ _ _ _ _ _ _ _ q40 q87 (@plot_proof q14 _ q87) :); have q89 := (Plot.app q23 (Plot.app (Plot.asLegal q13 q14) q19) :); have q90 := (Plot.app q89
                                                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q38) :); have q133 : (∀ (q91 : NSA.Obj.El q14.obj), Scale.Mod G (min (max (q16 q91) 0) 1)) := (fun (q91 : NSA.Obj.El q14.obj) =>
                                                                     let q93 := (max (q16 q91) 0 :); let q94 := (min q93 1 :); let q96 := (Tropic.Op.sub q47 q48 q94 :); let q97 := (Tropic.Op.sub q47 q93 q94 :);
                                                                     have q98 := (Tropic.spot_intro q47 ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q94) fun h => q96)) (Tropic.fork q47 4
                                                                     (Tropic.fork q47 3 (fun h => Tropic.Op.sub q47 q93 q55) q56) (Tropic.fork q47 5 (fun h => q93) fun h => q97)) }) 2 q96 15 rfl rfl :); have q99 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q94) fun h => q96)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q93 q55) q56) (Tropic.fork q47 5 (fun h => q93) fun h => q97)) }) 1 q94 15 rfl rfl :); have q100 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q94) fun h => q96)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q93 q55) q56) (Tropic.fork q47 5 (fun h => q93) fun h => q97)) }) 0 q48 15 rfl rfl :); have q101 := (Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q100
                                                                     (Tropic.Op.subRow q47 q48 q94) :); have q102 := (Tropic.Lin.ofZero _ _ false q94 _ (Tropic.Lin.rzNeg _ _ _ q101) :); have q112 := (Tropic.Lin.rzPlus _ _ _
                                                                     (@Tropic.Lin.rzNeg q47 _ _ (@Tropic.Lin.radd q47 _ _ _ (@Tropic.spot_intro q47 _ 3 _ 15 rfl rfl) q55 _ (@Tropic.spot_intro q47 _ 4 q55 15 (@Eq.refl (Hy ℝ) q55) rfl) q93 _
                                                                     (@Tropic.spot_intro q47 _ 5 q93 15 rfl rfl) (@Tropic.Op.subRow q47 q93 q55))) _ (@Tropic.Lin.rzPlus q47 _ _ (@Tropic.Lin.radd q47 _ q97 _
                                                                     (@Tropic.spot_intro q47 _ 6 q97 15 rfl rfl) q94 _ q99 q93 _ (@Tropic.spot_intro q47 _ 5 q93 15 rfl rfl) (@Tropic.Op.subRow q47 q93 q94)) _
                                                                     (Tropic.Lin.rzNeg _ _ _ q101)) :); have q113 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q96 _ q112) (Tropic.Pack.spot (Nat.pow 15 4))
                                                                     (@Tropic.Lin.ofGood q47 _ _ q96 _ q55 _ (@Tropic.spot_intro q47 _ 4 q55 15 (@Eq.refl (Hy ℝ) q55) rfl) q64) :); have q118 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q94) fun h => q96)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q93 q55) q56) (Tropic.fork q47 5 (fun h => q93) fun h => q97)) }) 6 q97 15 rfl rfl :); have q119 := (Tropic.spot_intro q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q94) fun h => q96)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q93 q55) q56) (Tropic.fork q47 5 (fun h => q93) fun h => q97)) }) 3 (Tropic.Op.sub q47 q93 q55) 15 rfl rfl :);
                                                                     have q120 := (Tropic.Lin.ofGood _ _ true q96 false _ _ q119 (Tropic.Op.maxY q47 (q16 q91) q55) :); have q132 := (fun (q92 : ¬Scale.Mod G q94) => have q105 := (fun
                                                                     (q103 : Tropic.Cmp q47 q52 q94 q48) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q47 _ _ _ q48 _ q100 q94 _ q99 q92 q50 _
                                                                     (@Tropic.Mag.weak q47 _ _ q52 q94 _ q99 q48 _ q100 q103 (@Tropic.Step.cmp_z q47 _ q94 q48 q92) (Tropic.Mag.twoMark q47 (Scale.v G)))
                                                                     (@Tropic.checked q47 _ _ 15 rfl rfl)) :); have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q100 q105 :); have q109 := (fun (q95 : ¬Tropic.Cmp q47 q52 q94 q96) =>
                                                                     have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q106 (Tropic.Pack.spot (Nat.pow 15 2))
                                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q98 q95) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q47 _ 1 q94 15 rfl rfl) _
                                                                     (Tropic.Lin.plus _ _ _ _ _ q102 _ q107) 0 (@Tropic.checked q47 _ _ 15 rfl rfl) (Tropic.Step.cmp_z q47 (Scale.v G) q94 q48 q92) :) :);
                                                                     have q110 := (Tropic.Mag.weak _ _ _ _ _ _ q99 _ _ q98 (Classical.byContradiction q109) (Tropic.Step.cmp_z q47 (Scale.v G) q94 q48 q92) (Tropic.Mag.twoMark q47
                                                                     (Scale.v G)) :); have q116 := (fun (q114 : ¬Tropic.Good q47 false false q97) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) (Tropic.Step.cmp_z q47
                                                                     (Scale.v G) q94 q48 q92) (Tropic.Op.minComp q47 q93 q48 q114) :); have q117 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q116) :);
                                                                     have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                     (Tropic.Lin.ofGood _ _ _ q96 _ _ _ q118 q117) :); have q126 := (fun (q123 : Tropic.Good q47 true true q96) => have q124 := (Tropic.Step.sign_zero _ q96
                                                                     (Tropic.Op.minY q47 q93 q48) q123 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) (Tropic.Step.cmp_z q47 (Scale.v G) q94 q48 q92) q124 :) :);
                                                                     have q128 := (fun (q111 : ¬Tropic.Cmp q47 q52 q96 q48) => have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q100 q111) _ q121 :); (Tropic.Lin.finish q47
                                                                     ({ base := 15, env := Tropic.fork q47 2 (Tropic.fork q47 0 q54 (Tropic.fork q47 1 (fun h => q94) fun h => q96)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h =>
                                                                     Tropic.Op.sub q47 q93 q55) q56) (Tropic.fork q47 5 (fun h => q93) fun h => q97)) }) true q96 true (Tropic.Pack.spot (Nat.pow 15 2)) q98 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
                                                                     (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q122) 0
                                                                     (@Tropic.checked q47 _ _ 15 rfl rfl) q126 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) (Tropic.Step.cmp_z q47
                                                                     (Scale.v G) q94 q48 q92) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ q100 (Classical.byContradiction q128) q129 (Tropic.Mag.twoMark q47 (Scale.v G)) :);
                                                                     have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q47 _ 0 q48 15 rfl rfl) _ _ (@Tropic.spot_intro q47 _ 1 q94 15 rfl rfl) q92 q50 _
                                                                     (Tropic.Mag.plus _ _ _ _ q110 _ q130) (@Tropic.checked q47 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :); (Classical.byContradiction q132 :) :);
                                                                     have q134 := (@Plot.app _ _ _ _ _ _ _ _ q90 q133 (@plot_proof q14 _ q133) :); (Plot.app (Plot.app q22 q88) q134 :) :); (@plot_fun q10 (fun i => NSA.Obj.El q17) (fun i x =>
                                                                     Flag (q4 (ieval q7 (ieval q11 i)))) (internalSpace Dyn) (space C) (fun i => instLawElInternalSpaceDyn q17) (fun i x => instLawSpace) (fun i t => scale (q8 (ieval q11 i))
                                                                     (1 - min (max t 0) 1) (q170 t) + scale (q12 i) (min (max t 0) 1) (q214 t)) q135 :) :); (@plot_fun q6 (fun i => Flag (q4 (ieval q7 i))) (fun i x => NSA.Obj.El q17 → Flag
                                                                     (q4 (ieval q7 i))) (space C) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@space G κ C)) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i Y t => scale (q8 i)
                                                                     (1 - min (max t 0) 1) (q170 t) + scale Y (min (max t 0) 1) (q214 t)) q216 :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x => Flag (q4 i) → NSA.Obj.El q17 → Flag
                                                                     (q4 i)) (space C) q219 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X Y t => scale X (1 - min (max t 0) 1) (q170 t) + scale Y (min (max t 0) 1)
                                                                     (q214 t)) q218 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → Flag x → NSA.Obj.El q17 → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                              (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom (space C) q219) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                                              instLawForallHom) (fun i {V} X Y t => scale X (1 - min (max t 0) 1) (q170 t) + scale Y (min (max t 0) 1) (q214 t)) q221 :))
theorem legal_clamp : Legal (@clamp G κ C) := by unfold clamp; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                   fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (legal_inf J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                   (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (legal_sup J_5) (Plot.app
                                                   (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                   (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                   (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (legal_const J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
                                                   (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                   (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))
                                                   (plot_proof fun i => x_4 (ieval r_4 i))))) (Plot.app (Plot.app (Plot.app (legal_const J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5)
  (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (plot_proof fun i => x_5 i))
theorem legal_clip : Legal (@clip G κ C) := by unfold clip; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                 (Plot.app (Plot.app (legal_clamp J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                 (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read
                                                 ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_proof fun i => Scale.Mod.neg (x_3 i))) (plot_proof
  fun i => x_3 i)

variable {X Y X' Y' : V.Flag} {s r : Grain G} {u : V.Sub}
variable {a b c d t : ℝˢ} {ma : G.Mod a} {mb : G.Mod b}

theorem cut_add_le : (X + Y).cut t ≤ u ↔
    ∀ x y, t ≤ x + y → X.cut x ⊓ Y.cut y ≤ u :=
  cut_combine_le

theorem le_cut_add (h : t ≤ a + b) : X.cut a ⊓ Y.cut b ≤ (X + Y).cut t :=
  cut_add_le.mp le_rfl a b h

theorem add_mono (h : X ≤ X') (k : Y ≤ Y') : X + Y ≤ X' + Y' := combine_mono h k

theorem On.add (h : X.On s) (k : Y.On r) : (X + Y).On (s+r) :=
  h.combine k fun _ x _ y => Grain.add_mem x y

theorem Within.add (h : X.Within a b) (k : Y.Within c d) :
    (X + Y).Within (a+c) (b+d) := h.combine k

theorem box.add (h : X.box a) (k : Y.box b) : (X + Y).box (a+b) := by
  unfold box; rw [neg_add]; exact Within.add h k

@[simp] theorem cut_shift : (X.shift a ma).cut t = X.cut (t - a) :=
  cut_rescore_of fun _ => sub_le_iff_le_add

theorem shift_mono (h : X ≤ X') (k : a ≤ b) : X.shift a ma ≤ X'.shift b mb :=
  fun t => by rw [cut_shift,cut_shift]; exact (h _).trans (X'.antitone (by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                            let q4 := Tropic.Op.sub q3 (t - b) (t - a)
                                                                            have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t - b) (Tropic.fork q3 1 (fun h => b) fun h => t))
                                                                                                                 (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => t - a) fun h => a) (Tropic.fork q3 5 (fun h => q4) fun h =>
                                                                              Tropic.Op.sub q3 a b)) }) 0 (t - b) 15 rfl rfl
                                                                            have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t - b) (Tropic.fork q3 1 (fun h => b) fun h => t))
                                                                                                                 (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => t - a) fun h => a) (Tropic.fork q3 5 (fun h => q4) fun h =>
                                                                              Tropic.Op.sub q3 a b)) }) 1 b 15 rfl rfl
                                                                            have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t - b) (Tropic.fork q3 1 (fun h => b) fun h => t))
                                                                                                                 (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => t - a) fun h => a) (Tropic.fork q3 5 (fun h => q4) fun h =>
                                                                              Tropic.Op.sub q3 a b)) }) 2 t 15 rfl rfl
                                                                            have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 t b)
                                                                            have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 a 15 rfl rfl) _ _ q7 (Tropic.Op.subRow q3 t a)
                                                                            have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                            have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 5 q4 15 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) _ _ q5 (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) b _ q6 a _
                                                                              (@Tropic.spot_intro q3 _ 4 a 15 rfl rfl) (@Tropic.Op.subRow q3 a b))
                                                                            have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                            have q13 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t - b) (Tropic.fork q3 1 (fun h => b) fun h => t))
                                                                                                                  (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => t - a) fun h => a) (Tropic.fork q3 5 (fun h => q4) fun h =>
                                                                              Tropic.Op.sub q3 a b)) }) 6 (Tropic.Op.sub q3 a b) 15 rfl rfl
                                                                            have q14 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 a b)) (Tropic.Op.leSub q3 a b) k
                                                                            have q15 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14)
                                                                            have q19 := fun (q1 : ¬t - b ≤ t - a) => have q17 := (fun (q16 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q16) :);
                                                                              (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t - b) (Tropic.fork q3 1 (fun h => b) fun h => t)) (Tropic.fork q3 4
                                                                                 (Tropic.fork q3 3 (fun h => t - a) fun h => a) (Tropic.fork q3 5 (fun h => q4) fun h => Tropic.Op.sub q3 a b)) }) true q4 true (Tropic.Pack.spot
                                                                                 (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q15 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q17 :)
                                                                            exact Classical.byContradiction q19)))

theorem On.shift (hx : X.On s) (h : ∀ x ∈ s, x + a ∈ r) :
    (X.shift a ma).On r := hx.rescore h

theorem Within.shift (hx : X.Within c d) (a) (ma : G.Mod a) :
    (X.shift a ma).Within (c+a) (d+a) := hx.rescore

theorem box.shift (hx : X.box c) (a) (ma : G.Mod a) :
    (X.shift a ma).box (c + |a|) :=
  (Within.shift hx a ma).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := c + |a|
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := Tropic.Op.neg q4 a
                                   let q6 := Tropic.Step.zero q4
                                   let q7 := Tropic.Op.sub q4 (-q2) (-c + a)
                                   let q8 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => a) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                                                     Tropic.Op.sub q4 |a| q5) fun h => |a|))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => c) (Tropic.fork q4 6 (fun h => q2) fun h => -q2)) (Tropic.fork q4 8 (fun h => -c)
                                     (Tropic.fork q4 9 (fun h => -c + a) fun h => q7))) }
                                   have q9 := Tropic.spot_intro q4 q8 3 (Tropic.Op.sub q4 |a| q5) 25 rfl rfl
                                   have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 0 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 (|a|) 25 rfl rfl) (Tropic.Op.subRow q4 (|a|) q5)
                                   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 5 c 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 (|a|) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 6 q2 25 rfl rfl) rfl
                                   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzNeg _ _ _ q11)
                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 a 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 25 rfl rfl) (Tropic.Op.negRow q4 a)
                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 8 (-c) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 5 c 25 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 25 rfl rfl) (Tropic.Op.negRow q4 c)
                                   have q15 := Tropic.Lin.radd q4 q8 (-q2) (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q4 q8 7 (-q2) 25 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q4 q8 6 q2 25 rfl rfl) q6
                                     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q8 2 q6 25 rfl rfl) (Tropic.Op.negRow q4 q2)
                                   have q16 := Tropic.Lin.rzNeg q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) q15
                                   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (Tropic.spot_intro q4 q8 8 (-c) 25 rfl rfl) a _ (Tropic.spot_intro q4 q8 1 a 25 rfl rfl) _ _
                                     (@Tropic.spot_intro q4 q8 9 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (@Tropic.spot_intro q4 q8 10 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 9 _ 25 rfl rfl) _ _
                                     (Tropic.spot_intro q4 q8 7 (-q2) 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q14) _ q17
                                   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12) _ q18
                                   have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 2 q6 25 rfl rfl) q20
                                   have q22 := Tropic.Lin.ofGood _ _ true q7 false _ _ q9 (Tropic.Op.maxY q4 a q5)
                                   have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 2)) q21 (Tropic.Pack.spot (Nat.pow 25 3)) q22
                                   have q24 := Tropic.Lin.plus q4 q8 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))))))
                                     (Tropic.Lin.ofZero _ _ true q7 _ q19) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) q23
                                   have q28 := fun (q1 : ¬-q2 ≤ -c + a) => have q26 := (fun (q25 : Tropic.Good q4 true true q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q25) :);
                                     (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 25 10)) (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                        (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                        (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                        (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))) q24 0
                                        (@Tropic.checked q4 q8 _ 25 rfl rfl) q26 :)
                                   exact Classical.byContradiction q28)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                              let q4 := Tropic.Op.sub q3 (c + a) (c + |a|)
                                                                              have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => c) (Tropic.fork q3 1 (fun h => a) fun h => c + a))
                                                                                                                   (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 |a| a) fun h => |a|) (Tropic.fork q3 5 (fun h => c + |a|)
                                                                                fun h => q4)) }) 0 c 15 rfl rfl
                                                                              have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => c) (Tropic.fork q3 1 (fun h => a) fun h => c + a))
                                                                                                                   (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 |a| a) fun h => |a|) (Tropic.fork q3 5 (fun h => c + |a|)
                                                                                fun h => q4)) }) 1 a 15 rfl rfl
                                                                              have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => c) (Tropic.fork q3 1 (fun h => a) fun h => c + a))
                                                                                                                   (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 |a| a) fun h => |a|) (Tropic.fork q3 5 (fun h => c + |a|)
                                                                                fun h => q4)) }) 2 (c + a) 15 rfl rfl
                                                                              have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (c + a))
                                                                              have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) a _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl)
                                                                                (@Tropic.Op.subRow q3 _ a))
                                                                              have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ c _ q5 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) _ _
                                                                                (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _
                                                                                (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ _)))
                                                                              have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9) _ q10
                                                                              have q12 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => c) (Tropic.fork q3 1 (fun h => a) fun h => c + a))
                                                                                                                    (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 |a| a) fun h => |a|) (Tropic.fork q3 5 (fun h => c + |a|)
                                                                                fun h => q4)) }) 3 (Tropic.Op.sub q3 |a| a) 15 rfl rfl
                                                                              have q13 := Tropic.Lin.ofGood _ _ true q4 false _ _ q12 (Tropic.Op.maxX q3 a (Tropic.Op.neg q3 a))
                                                                              have q14 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) (Tropic.Pack.spot (Nat.pow 15 3)) q13
                                                                              have q18 := fun (q1 : ¬c + a ≤ c + |a|) => have q16 := (fun (q15 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q15) :);
                                                                                (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => c) (Tropic.fork q3 1 (fun h => a) fun h => c + a)) (Tropic.fork q3 4
                                                                                   (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 |a| a) fun h => |a|) (Tropic.fork q3 5 (fun h => c + |a|) fun h => q4)) }) true q4 true (Tropic.Pack.spot
                                                                                   (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                                                   (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 3))) q14 0
                                                                                   (@Tropic.checked q3 _ _ 15 rfl rfl) q16 :)
                                                                              exact Classical.byContradiction q18))

theorem cut_scale (h : 0 < a) : (X.scale a ma).cut t = X.cut (t / a) :=
  cut_rescore_of fun x => by simp only [max_eq_left h.le,div_le_iff₀' h]

theorem scale_mono (h : X ≤ X') : X.scale a ma ≤ X'.scale a ma := rescore_mono h

theorem On.scale (hx : X.On s) (h : ∀ x ∈ s, max a 0 * x ∈ r) :
    (X.scale a ma).On r := hx.rescore h

theorem Within.scale (hx : X.Within c d) (a) (ma : G.Mod a) :
    (X.scale a ma).Within (max a 0 * c) (max a 0 * d) := hx.rescore

theorem box.scale (hx : X.box c) (a) (ma : G.Mod a) :
    (X.scale a ma).box (max a 0 * c) := by
  unfold box; rw [← mul_neg]; exact Within.scale hx a ma

theorem seg_mono (h : X ≤ X') (k : Y ≤ Y') : X.seg Y t ≤ X'.seg Y' t :=
  add_mono (scale_mono h) (scale_mono k)

set_option maxHeartbeats 4000000 in
theorem Within.seg (hx : X.Within a b) (hy : Y.Within a b) (t) :
    (X.seg Y t).Within a b := by
  let z := min (max t 0) 1
  have ez : 0 ≤ z ∧ z ≤ 1 := by unfold z; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := max t 0
                                           let q3 := min q2 1
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.zero q5
                                           let q7 := Tropic.Step.one q5
                                           let q8 := Tropic.Op.sub q5 q3 q7
                                           let q9 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                                                             Tropic.Op.sub q5 q2 q3)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q3) fun h => Tropic.Op.sub q5 q7 q3) (Tropic.fork q5 6 (fun h => q7) fun h => q8)) }
                                           have q10 := Tropic.spot_intro q5 q9 0 (Tropic.Op.sub q5 q2 q6) 11 rfl rfl
                                           have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q5 q9 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q6)
                                           have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
                                           have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                           have q14 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                           have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q9 1 q6 11 rfl rfl) q14
                                           have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q13) (Tropic.Pack.spot (Nat.pow 11 1)) q15
                                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) q7 _
                                             (Tropic.spot_intro q5 q9 6 q7 11 rfl rfl) (@Tropic.Op.subRow q5 q7 q3))) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (Tropic.spot_intro q5 q9 7 q8 11 rfl rfl) q7 _
                                             (Tropic.spot_intro q5 q9 6 q7 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) (@Tropic.Op.subRow q5 q3 q7)))
                                           have q23 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) (Tropic.Op.minY q5 q2 q7)
                                           have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q22) (Tropic.Pack.spot (Nat.pow 11 5)) q23
                                           have q26 := fun (q21 : ¬Tropic.Good q5 true true q8) => Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q9 7 q8 11 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))
                                             (Tropic.Pack.spot (Nat.pow 11 5))) q24 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q21
                                           have q27 := @Iff.mpr (q3 ≤ 1) (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q3 q7) (Classical.byContradiction q26)
                                           have q39 := fun (q37 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q37)
                                           have q44 := Tropic.Lin.ofGood _ _ true q3 false _ _ q10 (Tropic.Op.maxY q5 t q6)
                                           have q46 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                             (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1))) 11 rfl rfl
                                           have q48 := fun (q1 : ¬(0 ≤ q3 ∧ q3 ≤ 1)) => have q28 := (fun (q20 : Tropic.Good q5 true false q3) => q1 (@And.intro (0 ≤ q3) _ q20 q27) :); have q30 := (fun (q19 : Tropic.Promo q5 true q7 q3) =>
                                             Tropic.Step.promo_sign _ _ _ _ q19 (Tropic.Step.sign_cover _ _ q28) :); have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) q30 :); have q36 := (fun
                                             (q18 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7 (Tropic.Op.sub q5 q7 q3)) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) q18 :);
                                             have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q5 q9 _ q7 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 5 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) q7 _
                                             (Tropic.spot_intro q5 q9 6 q7 11 rfl rfl) (@Tropic.Op.subRow q5 q7 q3))) _ q33 :); (Tropic.Lin.finish q5 q9 true q7 true (Tropic.Pack.spot (Nat.pow 11 6))
                                             (Tropic.spot_intro q5 q9 6 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q34 0
                                             (@Tropic.checked q5 q9 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q41 := (fun (q17 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q2 q3)) => Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q36) q39 (Tropic.Op.minComp _ _ q7 q17) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
                                             (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q43 :);
                                             (Tropic.Lin.finish q5 q9 true q3 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q9 4 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q45) 0 q46 q28 :)
                                           exact Classical.byContradiction q48)
  have h := (hx.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := 1 - z
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Tropic.Step.one q5
                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                      let q10 := Tropic.Step.two q5
                      let q11 := Tropic.Op.sub q5 z q6
                      let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q11) fun h => z) }
                      have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 z 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) (Tropic.Op.subRow q5 q6 z)
                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 z 9 rfl rfl) (Tropic.Op.subRow q5 z q6)
                      have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                      have q23 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q5 q12 3 z 9 rfl rfl) (And.left ez)
                      have q34 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                      have q36 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 q11) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) q9 :);
                        have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q15) (Tropic.Pack.spot (Nat.pow 9 2)) q16 :); (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 9 1))
                        (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 9 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))
                        (Tropic.Pack.spot (Nat.pow 9 2))) q17 0 (@Tropic.checked q5 q12 _ 9 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) _ _
                        (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q29 := (fun (q26 : Tropic.Good q5 true false q11) =>
                        have q27 := (Tropic.Step.sign_zero _ _ q26 (@Iff.mp _ _ (@Tropic.Op.leSub q5 z q6) (@And.right _ _ ez)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5
                        (Scale.v G) q2 q6 q1) q27 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q10 q11 q6) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) q21 :);
                        have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q22 (Tropic.Pack.spot (Nat.pow 9 3)) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                        (@Tropic.Lin.ofZero q5 q12 _ q11 _ q14) _ q24 :); (Tropic.Lin.finish q5 q12 true q11 false (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))
                        (Tropic.Pack.spot (Nat.pow 9 3)))) q25 0 (@Tropic.checked q5 q12 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                        have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) (Classical.byContradiction q31) q32 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                        have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 9 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q20 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                      exact Classical.byContradiction q36)) (1-z)).add (hy.scale (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                 let q5 := Tropic.Step.one q4
                                                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => z) fun h =>
                                                                                   Tropic.Op.sub q4 z q5) }) 0 q5 7 rfl rfl
                                                                                 have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => z) fun h => Tropic.Op.sub q4 z q5) }) 2
                                                                                   (Tropic.Op.sub q4 z q5) 7 rfl rfl
                                                                                 have q11 := @Iff.mp (z ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 z q5)) (Tropic.Op.leSub q4 z q5) (And.right ez)
                                                                                 have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => z) fun h =>
                                                                                   Tropic.Op.sub q4 z q5) }) 1 z 7 rfl rfl
                                                                                 have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => z) fun h => Tropic.Op.sub q4 z q5) })
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                                 have q23 := fun (q1 : ¬Scale.Mod G z) => have q16 := (fun (q14 : Tropic.Good q4 true true z) => Tropic.Step.cmp_z q4 (Scale.v G) z q5 q1
                                                                                   (Tropic.Step.sign_zero q4 z (And.left ez) q14) :); have q18 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) z q5) => have q12 := (Tropic.Lin.plus _ _ _ _
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                   (Tropic.Lin.ofGood _ _ _ z _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ z _ (@Tropic.Lin.radd q4 _ _ _
                                                                                   (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) z _ (@Tropic.spot_intro q4 _ 1 z 7 rfl rfl)
                                                                                   (@Tropic.Op.subRow q4 z q5))) _ q12 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => z) fun h =>
                                                                                   Tropic.Op.sub q4 z q5) }) true z true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 z 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :);
                                                                                   have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q9 (Classical.byContradiction q18) (Tropic.Step.cmp_z q4 (Scale.v G) z q5 q1) (Tropic.Mag.twoMark q4
                                                                                   (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q19 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                                                 exact Classical.byContradiction q23)) z)
  rw [max_eq_left ez.1,max_eq_left (sub_nonneg.mpr ez.2),
    ← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul] at h
  exact h

@[simp] theorem cut_clamp : (X.clamp a b ma mb).cut t =
    if b < t then ⊥ else if t ≤ a then ⊤ else X.cut t := by
  simp only [clamp,cut_inf,cut_sup,cut_const,← not_le]
  split_ifs <;> simp

@[simp] theorem cut_clip : (X.clip b mb).cut t =
    if b < t then ⊥ else if t ≤ -b then ⊤ else X.cut t := cut_clamp

theorem On.clamp (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s) :
    (X.clamp a b ma mb).On s :=
  (hx.sup (on_const ha)).inf (on_const hb)

theorem clamp_within (h : a ≤ b) : (X.clamp a b ma mb).Within a b where
  low k := by rw [cut_clamp, if_neg (not_lt.mpr (k.trans h)), if_pos k]
  high k := by rw [cut_clamp, if_pos k]

theorem Within.clamp (hx : X.Within a b) : X.clamp a b ma mb = X :=
  let ⟨h,k⟩ := (within_iff X a b ma mb).mp hx
  by rw [Flag.clamp,sup_eq_left.mpr h,inf_eq_left.mpr k]

theorem clip_box (h : 0 ≤ b) : (X.clip b mb).box b := clamp_within (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        let q4 := Tropic.Op.sub q3 (-b) b
                                                                        have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3)
                                                                          fun h => q4) }) 0 (-b) 11 rfl rfl
                                                                        have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3)
                                                                          fun h => q4) }) 1 b 11 rfl rfl
                                                                        have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3)
                                                                          fun h => q4) }) 2 (Tropic.Step.zero q3) 11 rfl rfl
                                                                        have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 b)
                                                                        have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 11 rfl rfl) b _ q6 _ _ q5 (@Tropic.Op.subRow q3 _ b))
                                                                        have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                        have q11 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                        have q12 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Tropic.Step.of_zero _ _ true q11)
                                                                        have q13 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q6 h) 2
                                                                        have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q12 _ q13
                                                                        have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) _ q14
                                                                        have q19 := fun (q1 : ¬-b ≤ b) => have q17 := (fun (q16 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ b) q16) :);
                                                                          (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h =>
                                                                             q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) q15 0
                                                                             (@Tropic.checked q3 _ _ 11 rfl rfl) q17 :)
                                                                        exact Classical.byContradiction q19))

theorem box.clip (hx : X.box b) : X.clip b mb = X := hx.clamp

theorem scale_of_nonpos (h : a ≤ 0) : X.scale a ma = 0 := by
  obtain ⟨_,_,_,hx⟩ := X.exists_box
  have k := hx.scale a ma
  rw [max_eq_right h,zero_mul] at k
  obtain ⟨l,r⟩ := (within_iff (ma := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => -0) fun h => Tropic.Step.zero q3 }) 0 (-0) 5 rfl rfl
                              have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => -0) fun h => Tropic.Step.zero q3 }) 1 (Tropic.Step.zero q3) 5 rfl rfl
                              have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.negRow q3 (Tropic.Step.zero q3))
                              have q7 := Tropic.Lin.ofZero q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => -0) fun h => Tropic.Step.zero q3 }) false (-0) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) (Tropic.Lin.rzNeg _ _ _ q6)
                              have q10 := fun (q1 : ¬Scale.Mod G (-0)) => have q8 := (Tropic.Step.cmp_z q3 (Scale.v G) (-0) (Tropic.Step.one q3) q1 :);
                                (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q8 :)
                              exact Classical.byContradiction q10)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                              exact Classical.byContradiction q5)) _ (-0) 0).mp k
  exact le_antisymm r (by simpa using l)

set_option maxHeartbeats 4000000 in
theorem On.trim (hx : X.On s) (hx' : X.Within a b)
    (h : ∀ x ∈ s, min (max x a) b ∈ r) : X.On r := by
  -- clamp support
  constructor
  · intro t u k
    rcases le_or_gt u a with l | l
    · rw [hx'.low l]; exact le_top
    rcases lt_or_ge b t with m | m
    · rw [hx'.high m]; exact bot_le
    exact hx.le fun x e w => by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := max x a
                                 let q5 := min q4 b
                                 let q6 := Tropic.Op.sub q3 u a
                                 let q7 := Tropic.Op.sub q3 u x
                                 let q8 := Tropic.Op.sub q3 q4 x
                                 let q9 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 a) fun h => a) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3
                                                                   (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 u q5) (Tropic.fork q3 6 (fun h => u) fun h => q6))
                                   (Tropic.fork q3 8 (fun h => q7) (Tropic.fork q3 9 (fun h => x) fun h => q8))) }
                                 have q10 := Tropic.spot_intro q3 q9 0 (Tropic.Op.sub q3 q4 a) 17 rfl rfl
                                 have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q3 q9 1 a 17 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q4 17 rfl rfl) (Tropic.Op.subRow q3 q4 a)
                                 have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 3 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 4 q5 17 rfl rfl) q4 _ (Tropic.spot_intro q3 q9 2 q4 17 rfl rfl)
                                   (@Tropic.Op.subRow q3 q4 q5))
                                 have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 5 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 4 q5 17 rfl rfl) u _ (@Tropic.spot_intro q3 q9 6 u 17 rfl rfl)
                                   (@Tropic.Op.subRow q3 u q5)) _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q6 _ (@Tropic.spot_intro q3 q9 7 q6 17 rfl rfl) a _ (Tropic.spot_intro q3 q9 1 a 17 rfl rfl) u _
                                   (@Tropic.spot_intro q3 q9 6 u 17 rfl rfl) (@Tropic.Op.subRow q3 u a)))
                                 have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12) _ q13
                                 let q16 := Tropic.Step.two q3
                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 10 q8 17 rfl rfl) _ _ (Tropic.spot_intro q3 q9 9 x 17 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q4 17 rfl rfl) (Tropic.Op.subRow q3 q4 x)
                                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q7 _ (Tropic.spot_intro q3 q9 8 q7 17 rfl rfl) x _ (@Tropic.spot_intro q3 q9 9 x 17 rfl rfl) u _
                                   (@Tropic.spot_intro q3 q9 6 u 17 rfl rfl) (@Tropic.Op.subRow q3 u x))) _ q17
                                 have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzPlus q3 q9 _ q12 _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 5 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 4 q5 17 rfl rfl) u _
                                   (@Tropic.spot_intro q3 q9 6 u 17 rfl rfl) (@Tropic.Op.subRow q3 u q5)))
                                 let q23 := Tropic.Op.sub q3 t q5
                                 let q24 := Tropic.Op.sub q3 t b
                                 let q25 := Tropic.Op.sub q3 t x
                                 let q26 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 b q5) fun h => q5) (Tropic.fork q3 2 (fun h => b) (Tropic.fork q3 3
                                                                    (fun h => q23) fun h => t))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q24) (Tropic.fork q3 6 (fun h => q8) fun h => x)) (Tropic.fork q3 8 (fun h => q4)
                                   (Tropic.fork q3 9 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q25))) }
                                 have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q26 3 q23 17 rfl rfl) _ _ (Tropic.spot_intro q3 q26 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q3 q26 4 t 17 rfl rfl) (Tropic.Op.subRow q3 t q5)
                                 have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q26 5 q24 17 rfl rfl) _ _ (Tropic.spot_intro q3 q26 2 b 17 rfl rfl) _ _ (Tropic.spot_intro q3 q26 4 t 17 rfl rfl) (Tropic.Op.subRow q3 t b)
                                 have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
                                 have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 _ 1 q5 17 rfl rfl) b _ (@Tropic.spot_intro q3 _ 2 b 17 rfl rfl)
                                   (@Tropic.Op.subRow q3 b q5)) _ q29
                                 have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q26 _ (@Tropic.Lin.radd q3 q26 q8 _ (@Tropic.spot_intro q3 q26 6 q8 17 rfl rfl) x _ (@Tropic.spot_intro q3 q26 7 x 17 rfl rfl) q4 _
                                   (@Tropic.spot_intro q3 q26 8 q4 17 rfl rfl) (Tropic.Op.subRow q3 q4 x))) _ (@Tropic.Lin.radd q3 q26 _ _ (@Tropic.spot_intro q3 q26 9 _ 17 rfl rfl) q5 _ (Tropic.spot_intro q3 q26 1 q5 17 rfl rfl) q4 _
                                   (@Tropic.spot_intro q3 q26 8 q4 17 rfl rfl) (@Tropic.Op.subRow q3 q4 q5))
                                 have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q3 q26 _ (Tropic.Lin.rzNeg _ _ _ q27) _ (@Tropic.Lin.radd q3 q26 q25 _ (@Tropic.spot_intro q3 q26 10 q25 17 rfl rfl) x _
                                   (@Tropic.spot_intro q3 q26 7 x 17 rfl rfl) t _ (Tropic.spot_intro q3 q26 4 t 17 rfl rfl) (@Tropic.Op.subRow q3 t x)))
                                 have q34 := Tropic.Lin.ofGood _ _ true q23 false _ _ (Tropic.spot_intro q3 q26 6 q8 17 rfl rfl) (Tropic.Op.maxX q3 x a)
                                 have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q33) (Tropic.Pack.spot (Nat.pow 17 6)) q34
                                 have q36 := @Iff.mp _ (Tropic.Good q3 true true q25) (Tropic.Op.leSub q3 t x) w
                                 have q37 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q3 q26 10 q25 17 rfl rfl) q36
                                 have q51 := @Iff.mp _ (Tropic.Good q3 true true q24) (Tropic.Op.leSub q3 t b) m
                                 have q52 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q3 q26 5 q24 17 rfl rfl) q51
                                 have q56 := fun (q22 : ¬t ≤ q5) => have q42 := (fun (q40 : Tropic.Good q3 true true q23) => q22 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t q5) q40) :); have q44 := (fun (q31 : ¬Tropic.Cmp q3 q16 q23
                                   (Tropic.Op.sub q3 q4 q5)) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q3 q26 9 _ 17 rfl rfl) q31 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 9))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q37 :); (Tropic.Lin.finish q3 q26 true q23 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q3 q26 3 q23 17 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.spot
                                   (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0
                                   (@Tropic.checked q3 q26 _ 17 rfl rfl) q42 :) :); have q47 := (fun (q45 : Tropic.Good q3 false false q23) => have q46 := (@Iff.mpr _ (Tropic.Good q3 true true q23) (Tropic.Op.leSub q3 t q5)
                                   (Tropic.Step.of_zero _ _ true q45) :); (q22 q46 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47 :); have q49 := (Tropic.Step.of_zero _ _ true
                                   (Tropic.Op.minComp q3 q4 b q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q3 q26 0 _ 17 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 17 0))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q30) _ q53 :);
                                   (Tropic.Lin.finish q3 q26 true q23 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q3 _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                                      (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 17 5))))) q54 0 (@Tropic.checked q3 q26 _ 17 rfl rfl) q42 :)
                                 have q57 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 u q5)) (Tropic.Op.leSub q3 u q5) (k _ (h _ e) (Classical.byContradiction q56))
                                 have q58 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q9 5 _ 17 rfl rfl) q57
                                 have q59 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q3 q9 3 _ 17 rfl rfl) (Tropic.Op.minX q3 q4 b)
                                 have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q58
                                 have q71 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q3 q9 3 _ 17 rfl rfl) (Tropic.Op.minX q3 q4 b)
                                 have q72 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q3 q9 5 _ 17 rfl rfl) q57
                                 have q73 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q72
                                 have q76 := fun (q74 : Tropic.Good q3 true true q6) => Iff.mp (Tropic.Op.ltNot q3 a u) l (@Iff.mpr _ _ (@Tropic.Op.leSub q3 u a) q74)
                                 have q78 := fun (q1 : ¬u ≤ x) => have q62 := (fun (q61 : Tropic.Good q3 true true q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 u x) q61) :); have q64 := (fun (q15 : ¬Tropic.Cmp q3 q16 q7 q8) =>
                                   have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q9 10 q8 17 rfl rfl) q15 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q19) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 17 10))) q20 :); (Tropic.Lin.finish q3 q9 true q7 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q3 q9 8 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q60) 0 (@Tropic.checked q3 q9 _ 17 rfl rfl) q62 :) :);
                                   have q67 := (fun (q65 : Tropic.Good q3 false false q7) => have q66 := (@Iff.mpr _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 u x) (Tropic.Step.of_zero _ _ true q65) :); (q1 q66 :) :);
                                   have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q67 :); have q69 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q3 x a q68) :); have q70 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ true q6 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q69) :);
                                   (Tropic.Lin.finish q3 q9 true q6 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
                                      (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q73) 0 (@Tropic.checked q3 q9 _ 17 rfl rfl) q76 :)
                                 exact Classical.byContradiction q78)
  · intro t k
    rcases le_or_gt t a with l | l
    · exact hx'.low l
    exact hx.full fun x e => by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := max x a
                                 let q5 := Tropic.Op.sub q3 t a
                                 let q6 := Tropic.Op.sub q3 t x
                                 let q7 := Tropic.Op.sub q3 q4 x
                                 let q8 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 a) fun h => a) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3
                                                                   (fun h => Tropic.Op.sub q3 q4 (min q4 b)) fun h => min q4 b))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 t (min q4 b)) (Tropic.fork q3 6 (fun h => t)
                                   fun h => q5)) (Tropic.fork q3 8 (fun h => q6) (Tropic.fork q3 9 (fun h => x) fun h => q7))) }
                                 have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q4 a) 17 rfl rfl
                                 have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 a 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q4 17 rfl rfl) (Tropic.Op.subRow q3 q4 a)
                                 have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 3 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 4 _ 17 rfl rfl) q4 _ (Tropic.spot_intro q3 q8 2 q4 17 rfl rfl)
                                   (@Tropic.Op.subRow q3 q4 _))
                                 have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 4 _ 17 rfl rfl) t _ (@Tropic.spot_intro q3 q8 6 t 17 rfl rfl)
                                   (@Tropic.Op.subRow q3 t _)) _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q5 _ (@Tropic.spot_intro q3 q8 7 q5 17 rfl rfl) a _ (Tropic.spot_intro q3 q8 1 a 17 rfl rfl) t _
                                   (@Tropic.spot_intro q3 q8 6 t 17 rfl rfl) (@Tropic.Op.subRow q3 t a)))
                                 have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ q12
                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 10 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 9 x 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q4 17 rfl rfl) (Tropic.Op.subRow q3 q4 x)
                                 have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q6 _ (Tropic.spot_intro q3 q8 8 q6 17 rfl rfl) x _ (@Tropic.spot_intro q3 q8 9 x 17 rfl rfl) t _
                                   (@Tropic.spot_intro q3 q8 6 t 17 rfl rfl) (@Tropic.Op.subRow q3 t x))) _ q15
                                 have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q3 q8 _ q11 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 4 _ 17 rfl rfl) t _
                                   (@Tropic.spot_intro q3 q8 6 t 17 rfl rfl) (@Tropic.Op.subRow q3 t _)))
                                 have q20 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 t (min q4 b))) (Tropic.Op.leSub q3 t (min q4 b)) (k _ (h _ e))
                                 have q21 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) q20
                                 have q22 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q3 q8 3 _ 17 rfl rfl) (Tropic.Op.minX q3 q4 b)
                                 have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q21
                                 have q34 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q8 3 _ 17 rfl rfl) (Tropic.Op.minX q3 q4 b)
                                 have q35 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) q20
                                 have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q35
                                 have q39 := fun (q37 : Tropic.Good q3 true true q5) => Iff.mp (Tropic.Op.ltNot q3 a t) l (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t a) q37)
                                 have q41 := fun (q1 : ¬t ≤ x) => have q25 := (fun (q24 : Tropic.Good q3 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t x) q24) :); have q27 := (fun (q14 : ¬Tropic.Cmp q3
                                   (Tropic.Step.two q3) q6 q7) => have q18 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q8 10 q7 17 rfl rfl) q14 :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ true q6 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q18 :); (Tropic.Lin.finish q3 q8 true q6 true (Tropic.Pack.spot (Nat.pow 17 8))
                                   (Tropic.spot_intro q3 q8 8 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                   (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q25 :) :); have q30 := (fun (q28 : Tropic.Good q3 false false q6) => have q29 := (@Iff.mpr _ (Tropic.Good q3 true true q6)
                                   (Tropic.Op.leSub q3 t x) (Tropic.Step.of_zero _ _ true q28) :); (q1 q29 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30 :); have q32 := (Tropic.Step.of_zero _ _ true
                                   (Tropic.Op.maxComp q3 x a q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q13) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
                                   (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q9 q32) :); (Tropic.Lin.finish q3 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                    (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q39 :)
                                 exact Classical.byContradiction q41)
  · intro t k
    rcases lt_or_ge b t with l | l
    · exact hx'.high l
    exact hx.empty fun x e => by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  let q4 := min (max x a) b
                                  let q5 := Tropic.Op.sub q3 t q4
                                  let q6 := Tropic.Op.sub q3 t b
                                  let q7 := Tropic.Op.sub q3 t x
                                  let q8 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 b q4) fun h => q4) (Tropic.fork q3 2 (fun h => b) (Tropic.fork q3 3
                                                                    (fun h => q5) fun h => t))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q6) (Tropic.fork q3 6 (fun h => q7) fun h => x)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3
                                    (max x a) x) (Tropic.fork q3 9 (fun h => max x a) fun h => Tropic.Op.sub q3 (max x a) q4))) }
                                  have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q5 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 17 rfl rfl) (Tropic.Op.subRow q3 t q4)
                                  have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 5 q6 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 b 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 17 rfl rfl) (Tropic.Op.subRow q3 t b)
                                  have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                  have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q8 0 _ 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 b 17 rfl rfl) (Tropic.Op.subRow q3 b q4)
                                  have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q11)
                                  have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 7 x 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 17 rfl rfl) (Tropic.Op.subRow q3 t x)
                                  have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 8 _ 17 rfl rfl) x _ (Tropic.spot_intro q3 q8 7 x 17 rfl rfl) _ _
                                    (@Tropic.spot_intro q3 q8 9 _ 17 rfl rfl) (@Tropic.Op.subRow q3 _ x)))
                                  have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 10 _ 17 rfl rfl) q4 _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) _ _
                                    (@Tropic.spot_intro q3 q8 9 _ 17 rfl rfl) (@Tropic.Op.subRow q3 _ q4)) _ (Tropic.Lin.rzNeg _ _ _ q9))
                                  have q23 := Tropic.spot_intro q3 q8 8 (Tropic.Op.sub q3 (max x a) x) 17 rfl rfl
                                  have q24 := Tropic.Lin.ofGood _ _ true q5 false _ _ q23 (Tropic.Op.maxX q3 x a)
                                  have q29 := fun (q27 : Tropic.Good q3 true true q5) => Iff.mp (Tropic.Op.ltNot q3 q4 t) (k _ (h _ e)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t q4) q27)
                                  have q35 := fun (q32 : Tropic.Good q3 false false q5) => have q33 := (@Iff.mpr _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 t q4) (Tropic.Step.of_zero _ _ true q32) :);
                                    (Iff.mp (Tropic.Op.ltNot q3 q4 t) (k _ (h _ e)) q33 :)
                                  have q39 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 t b) l
                                  have q40 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q8 5 q6 17 rfl rfl) q39
                                  have q43 := fun (q1 : ¬x < t) => have q19 := (fun (q18 : ¬Tropic.Op.le q3 t x) => q1 (Iff.mpr (Tropic.Op.ltNot q3 x t) q18) :); have q20 := (@Iff.mp _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 t x)
                                    (Classical.byContradiction q19) :); have q21 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q8 6 q7 17 rfl rfl) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                                    (Tropic.Lin.ofZero _ _ true q5 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q21 :); have q31 := (fun (q14 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 (Tropic.Op.sub q3 (max x a) q4)) =>
                                    have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q3 q8 10 _ 17 rfl rfl) q14 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q24 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 17 10))) q25 :); (Tropic.Lin.finish q3 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q3 q8 3 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q29 :) :);
                                    have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q35 :); have q37 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
                                    (@Tropic.spot_intro q3 q8 0 _ 17 rfl rfl) q37 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q40 :);
                                    (Tropic.Lin.finish q3 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                                       (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                       (Tropic.Lin.plus _ _ _ _ _ q13 _ q41) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q29 :)
                                  exact Classical.byContradiction q43)

theorem Within.trim (hx : X.Within a b) (hab : a ≤ b)
    (ma : G.Mod a) (mb : G.Mod b) :
    ∃ s, X.On s ∧ ∀ x ∈ s, a ≤ x ∧ x ≤ b := by
  obtain ⟨s,h⟩ := X.grain
  refine ⟨s.map (l := by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
    ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto a J)))) (legal_auto b J))) (fun x => min (max x a) b) (fun _ e => ((s.mod e).max ma).min mb),
    h.trim hx (fun x e => Grain.mem_map.mpr ⟨x,e,rfl⟩), ?_⟩
  intro x e
  obtain ⟨y,_,rfl⟩ := Grain.mem_map.mp e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := min (max y a) b
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Op.sub q4 q2 b
   let q6 := Tropic.Op.sub q4 a q2
   let q7 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 b q2) fun h => q2) (Tropic.fork q4 2 (fun h => b) (Tropic.fork q4 3 (fun h => q5) fun h =>
                                     Tropic.Op.sub q4 (max y a) a))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => a) fun h => max y a) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max y a) q2) (Tropic.fork q4 8 (fun h => q6) fun h =>
     Tropic.Op.sub q4 a b))) }
   have q8 := Tropic.spot_intro q4 q7 0 (Tropic.Op.sub q4 b q2) 13 rfl rfl
   have q9 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro q4 q7 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q7 2 b 13 rfl rfl) (Tropic.Op.subRow q4 b q2)
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 3 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q7 2 b 13 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 q2 13 rfl rfl) (Tropic.Op.subRow q4 q2 b)
   have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q12 := Tropic.Lin.ofGood _ _ true q5 false _ _ q8 (Tropic.Op.minY q4 (max y a) b)
   have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q11) (Tropic.Pack.spot (Nat.pow 13 0)) q12
   have q16 := Tropic.spot_intro q4 q7 9 (Tropic.Op.sub q4 a b) 13 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q7 2 b 13 rfl rfl) _ _ (Tropic.spot_intro q4 q7 5 a 13 rfl rfl) (Tropic.Op.subRow q4 a b)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 8 q6 13 rfl rfl) q2 _ (Tropic.spot_intro q4 q7 1 q2 13 rfl rfl) a _ (@Tropic.spot_intro q4 q7 5 a 13 rfl rfl)
     (@Tropic.Op.subRow q4 a q2))) _ q17
   have q19 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q18)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 7 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q4 q7 1 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ q2)) _
     (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 8 q6 13 rfl rfl) q2 _ (Tropic.spot_intro q4 q7 1 q2 13 rfl rfl) a _ (Tropic.spot_intro q4 q7 5 a 13 rfl rfl) (@Tropic.Op.subRow q4 a q2)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 4 _ 13 rfl rfl) a _ (Tropic.spot_intro q4 q7 5 a 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 13 rfl rfl)
     (@Tropic.Op.subRow q4 _ a))) _ q21
   have q23 := Tropic.spot_intro q4 q7 4 (Tropic.Op.sub q4 (max y a) a) 13 rfl rfl
   have q24 := Tropic.Lin.ofGood _ _ true q6 false _ _ q23 (Tropic.Op.maxY q4 y a)
   have q34 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 a b)) (Tropic.Op.leSub q4 a b) hab
   have q37 := fun (q15 : ¬Tropic.Good q4 true true q6) => have q29 := (fun (q20 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 (Tropic.Op.sub q4 (max y a) q2)) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q4 q7 7 _ 13 rfl rfl) q20 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q6 _ q22) _ q26 :); (Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q4 q7 8 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
     (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q27 0 (@Tropic.checked q4 q7 _ 13 rfl rfl) q15 :) :); have q31 := (fun
     (q30 : Tropic.Good q4 false false q6) => q15 (Tropic.Step.of_zero _ _ true q30) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q31 :); have q33 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.minComp _ _ _ q32) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q8 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))
     (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q34) :); (Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q4 q7 8 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q35) 0 (@Tropic.checked q4 q7 _ 13 rfl rfl) q15 :)
   have q38 := @Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 a q2) (Classical.byContradiction q37)
   have q42 := fun (q1 : ¬(a ≤ q2 ∧ q2 ≤ b)) => have q40 := (fun (q14 : Tropic.Good q4 true true q5) => have q39 := (And.intro q38 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 b) q14) :); (q1 q39 :) :);
     (Tropic.Lin.finish q4 q7 true q5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.spot (Nat.pow 13 0))) q13 0 (@Tropic.checked q4 q7 _ 13 rfl rfl) q40 :)
   exact Classical.byContradiction q42)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.CutMap
open NSA
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable (f : CutMap V W) (X : V.Flag)

@[simp] theorem map_shift (a ma) : f.map (X.shift a ma) = (f.map X).shift a ma :=
  f.map_rescore X

@[simp] theorem map_scale (a ma) : f.map (X.scale a ma) = (f.map X).scale a ma :=
  f.map_rescore X

@[simp] theorem map_clamp (a b ma mb) :
    f.map (X.clamp a b ma mb) = (f.map X).clamp a b ma mb := by
  ext1; simp; split_ifs <;> simp
@[simp] theorem map_clip (b mb) :
    f.map (X.clip b mb) = (f.map X).clip b mb := f.map_clamp ..

end OAI.NumberTheory.RankCircuits.HX.CutMap
